/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.DescentData

/-!
# Faithfully Flat Descent: The Adjunction and Equivalence (Layer 2)
-/

set_option maxHeartbeats 800000

open TensorProduct Algebra.TensorProduct CategoryTheory

universe u

namespace Descent

variable (A : Type u) (B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-! ### Category instance -/

noncomputable instance descentCategory :
    Category (DescentDatum (A := A) (B := B)) where
  Hom D D' := DescentHom A B D D'
  id D := DescentHom.id D
  comp f g := DescentHom.comp g f
  id_comp f := by apply DescentHom.ext; ext; rfl
  comp_id f := by apply DescentHom.ext; ext; rfl
  assoc f g h := by apply DescentHom.ext; ext; rfl

/-! ### The base change functor `F` -/

noncomputable def baseChangeFunctor :
    ModuleCat.{u} A ⥤ DescentDatum (A := A) (B := B) where
  obj M := baseChangeDatum (A := A) (B := B) M
  map f := baseChangeMor (A := A) (B := B) f.hom
  map_id M := by
    apply DescentHom.ext
    change
      LinearMap.baseChange B (ModuleCat.Hom.hom (𝟙 M)) =
        (LinearMap.id : (B ⊗[A] M) →ₗ[B] (B ⊗[A] M))
    apply LinearMap.ext
    intro x
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · rfl
    · intro b m
      rfl
    · intro x y hx hy
      calc
        LinearMap.baseChange B (ModuleCat.Hom.hom (𝟙 M)) (x + y)
            = LinearMap.baseChange B (ModuleCat.Hom.hom (𝟙 M)) x
                + LinearMap.baseChange B (ModuleCat.Hom.hom (𝟙 M)) y := by
                simp
        _ = LinearMap.id x + LinearMap.id y := by rw [hx, hy]
        _ = LinearMap.id (x + y) := by simp
  map_comp f g := by
    apply DescentHom.ext
    change
      LinearMap.baseChange B (ModuleCat.Hom.hom (f ≫ g)) =
        ((LinearMap.baseChange B (ModuleCat.Hom.hom g)) ∘ₗ
          (LinearMap.baseChange B (ModuleCat.Hom.hom f)))
    apply LinearMap.ext
    intro x
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · rfl
    · intro b m
      simp [LinearMap.baseChange_tmul, LinearMap.comp_apply, ModuleCat.hom_comp]
    · intro x y hx hy
      calc
        LinearMap.baseChange B (ModuleCat.Hom.hom (f ≫ g)) (x + y)
            = LinearMap.baseChange B (ModuleCat.Hom.hom (f ≫ g)) x
                + LinearMap.baseChange B (ModuleCat.Hom.hom (f ≫ g)) y := by
                simp
        _ = ((LinearMap.baseChange B (ModuleCat.Hom.hom g)) ∘ₗ
              (LinearMap.baseChange B (ModuleCat.Hom.hom f))) x
              +
              ((LinearMap.baseChange B (ModuleCat.Hom.hom g)) ∘ₗ
                (LinearMap.baseChange B (ModuleCat.Hom.hom f))) y := by
                rw [hx, hy]
        _ = (((LinearMap.baseChange B (ModuleCat.Hom.hom g)) ∘ₗ
              (LinearMap.baseChange B (ModuleCat.Hom.hom f))) (x + y)) := by
                simp

noncomputable def descentFunctor :
    DescentDatum (A := A) (B := B) ⥤ ModuleCat.{u} A where
  obj D := ModuleCat.of A (descentModule D)
  map g := ModuleCat.ofHom (descentMap g)
  map_id D := by apply ModuleCat.hom_ext; ext ⟨x, hx⟩; rfl
  map_comp f g := by apply ModuleCat.hom_ext; ext ⟨x, hx⟩; rfl

/-! ### The unit: `M → G(F(M))` -/

variable {A B}

/-- The unit map `M → G(F(M))` sending `m ↦ 1 ⊗ m`. -/
noncomputable def unitComponent (M : Type u) [AddCommGroup M] [Module A M] :
    M →ₗ[A] descentModule (baseChangeDatum (A := A) (B := B) M) where
  toFun m := ⟨(1 : B) ⊗ₜ[A] m, by
    rw [mem_descentModule]
    change (TensorProduct.comm A (B ⊗[A] M) B) (((1 : B) ⊗ₜ[A] m) ⊗ₜ[A] (1 : B)) =
      (1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] m)
    rw [TensorProduct.comm_tmul]⟩
  map_add' x y := Subtype.ext (tmul_add (1 : B) x y)
  map_smul' r x := by
    apply Subtype.ext
    change (1 : B) ⊗ₜ[A] (r • x) = r • ((1 : B) ⊗ₜ[A] x)
    rw [tmul_smul]

variable (A B)

/-! ### The counit: `F(G(N, α)) → (N, α)`

The counit sends `b ⊗ n ↦ b • n` via `LinearMap.liftBaseChange`. -/

/-- The counit morphism `F(G(D)) ⟶ D`. -/
noncomputable def counitComponent (D : DescentDatum (A := A) (B := B)) :
    (baseChangeDatum (A := A) (B := B) (descentModule D)) ⟶ D where
  f := LinearMap.liftBaseChange B (descentModule D).subtype
  compat := by
    -- Need: lTensor B (rS A ε) ∘ αCan = D.α ∘ rTensor B (rS A ε)
    -- where ε = liftBaseChange B subtype
    sorry

/-! ### The adjunction and equivalence

The adjunction `F ⊣ G` and the equivalence `Mod(A) ≌ Des(φ)` under faithful flatness.

The hom-set bijection is:
  `Hom_Des(F(M), (N, α)) ≅ Hom_A(M, G(N, α))`

Forward: `f ↦ (m ↦ f(1 ⊗ m))` which lands in G(N,α) by compatibility.
Backward: `g ↦ (b ⊗ m ↦ b • g(m))` extended by B-linearity.

### Remaining sorry's (all require faithful flatness):

1. **`counitComponent.compat`**: the action map is compatible with descent data.
   Provable by ext on pure tensors using the descent condition.

2. **`amitsurEquiv` surjectivity** (in Prerequisites.lean): the Amitsur complex
   `0 → M → B ⊗ M ⇉ (B ⊗ B) ⊗ M` is exact. This is the core faithful flatness input.

3. **`counitEquiv`**: the action map `B ⊗ G(N,α) → N` is an isomorphism.
   After base change to B, α provides a section, and faithful flatness descends.

4. **`descentEquivalence`**: packaging the above into a categorical equivalence.
-/

section Equivalence

variable [Module.FaithfullyFlat A B]

/-- **Unit is iso**: `M ≃ₗ[A] G(F(M))` when `B` is faithfully flat.

- Injectivity: from `FaithfullyFlat.tensorProduct_mk_injective`.
- Surjectivity: from Amitsur complex exactness. -/
noncomputable def unitEquiv (M : Type u) [AddCommGroup M] [Module A M] :
    M ≃ₗ[A] descentModule (baseChangeDatum (A := A) (B := B) M) := by
  apply LinearEquiv.ofBijective (unitComponent M)
  constructor
  · -- Injectivity
    intro x y hxy
    have h : ((1 : B) ⊗ₜ[A] x : (B ⊗[A] M)) = (1 : B) ⊗ₜ[A] y := by
      exact congrArg Subtype.val hxy
    exact Module.FaithfullyFlat.tensorProduct_mk_injective M h
  · -- Surjectivity: Amitsur complex exactness
    sorry

/-- **Counit is iso**: `B ⊗[A] G(N,α) ≃ₗ[A] N` when `B` is faithfully flat. -/
noncomputable def counitEquiv (D : DescentDatum (A := A) (B := B)) :
    (baseChangeDatum (A := A) (B := B) (descentModule D)).N ≃ₗ[A] D.N := by
  sorry

/-- **Faithfully flat descent**: `Mod(A) ≌ Des(φ)` for faithfully flat `A → B`. -/
noncomputable def descentEquivalence :
    ModuleCat.{u} A ≌ DescentDatum (A := A) (B := B) := by
  sorry

end Equivalence

end Descent
