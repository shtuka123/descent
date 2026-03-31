/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.Prerequisites

/-!
# Faithfully Flat Descent: The Category of Descent Data (Layer 1)

Given a ring map `φ : A → B`, we define the category `Des(φ)` of descent data
and the base change functor `F : Mod(A) → Des(φ)`.

## Main definitions

* `Descent.DescentDatum A B` : A descent datum consists of a `B`-module `N`, an `A`-linear
  isomorphism `α : N ⊗[A] B ≃ₗ[A] B ⊗[A] N`, and the cocycle condition.
* `Descent.DescentHom` : A morphism of descent data.
* `Descent.baseChangeDatum` : Sends an `A`-module `M` to the descent datum `(B ⊗[A] M, α_can)`.

## The cocycle condition

Given `α : N ⊗[A] B ≃ₗ[A] B ⊗[A] N`, the cocycle condition asks that the two
composite maps `(N ⊗[A] B) ⊗[A] B → (B ⊗[A] B) ⊗[A] N` agree:

  Path 1 (through the top-right corner):
    `(N ⊗ B) ⊗ B  →[α ⊗ id]  (B ⊗ N) ⊗ B  →[assoc]  B ⊗ (N ⊗ B)
      →[id ⊗ α]  B ⊗ (B ⊗ N)  →[assoc⁻¹]  (B ⊗ B) ⊗ N`

  Path 2 (the diagonal):
    `(N ⊗ B) ⊗ B  →[assoc]  N ⊗ (B ⊗ B)  →[comm]  (B ⊗ B) ⊗ N`

## References

* [Bourbaki, *Algèbre Commutative*, Ch. I §3]
* [Waterhouse, *Introduction to Affine Group Schemes*, Ch. 17]
-/

open TensorProduct Algebra.TensorProduct

universe u v w

namespace Descent

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-! ### The cocycle maps

We define the two paths from `(N ⊗[A] B) ⊗[A] B` to `(B ⊗[A] B) ⊗[A] N`
that appear in the cocycle condition.
-/

section CocycleMaps

variable {A B}
variable {N : Type w} [AddCommGroup N] [Module A N]

/-- Path 1 of the cocycle: apply `α` twice.

  `(N ⊗ B) ⊗ B →[α ⊗ id] (B ⊗ N) ⊗ B →[assoc] B ⊗ (N ⊗ B) →[id ⊗ α] B ⊗ (B ⊗ N) →[assoc⁻¹] (B ⊗ B) ⊗ N`
-/
noncomputable def cocycleLHS (α : N ⊗[A] B ≃ₗ[A] B ⊗[A] N) :
    (N ⊗[A] B) ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] N :=
  (TensorProduct.assoc A B B N).symm.toLinearMap ∘ₗ
    LinearMap.lTensor B α.toLinearMap ∘ₗ
    (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
    LinearMap.rTensor B α.toLinearMap

/-- Path 2 of the cocycle: the canonical rearrangement.

  `(N ⊗ B) ⊗ B →[assoc] N ⊗ (B ⊗ B) →[comm] (B ⊗ B) ⊗ N`
-/
noncomputable def cocycleRHS :
    (N ⊗[A] B) ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] N :=
  (TensorProduct.comm A N (B ⊗[A] B)).toLinearMap ∘ₗ
    (TensorProduct.assoc A N B B).toLinearMap

end CocycleMaps

/-! ### The descent datum structure -/

/-- A descent datum for a ring map `A → B` consists of:
- A `B`-module `N`
- An `A`-linear isomorphism `α : N ⊗[A] B ≃ₗ[A] B ⊗[A] N`
- The cocycle condition: the two paths from `(N ⊗ B) ⊗ B` to `(B ⊗ B) ⊗ N` agree -/
structure DescentDatum where
  /-- The underlying type of the `B`-module -/
  N : Type w
  [inst_acg : AddCommGroup N]
  [inst_modA : Module A N]
  [inst_modB : Module B N]
  [inst_ist : IsScalarTower A B N]
  /-- The descent isomorphism -/
  α : N ⊗[A] B ≃ₗ[A] B ⊗[A] N
  /-- The cocycle condition -/
  cocycle : cocycleLHS α = (cocycleRHS : (N ⊗[A] B) ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] N)

attribute [instance] DescentDatum.inst_acg DescentDatum.inst_modA
  DescentDatum.inst_modB DescentDatum.inst_ist

/-! ### Morphisms of descent data -/

/-- A morphism of descent data `D → D'` is a `B`-linear map `f : D.N → D'.N`
that is compatible with the descent isomorphisms:

  `(id_B ⊗ f) ∘ α_D = α_D' ∘ (f ⊗ id_B)`

i.e., the following diagram commutes:
N ⊗[A] B ---α_D--→ B ⊗[A] N
| |
f ⊗ id id ⊗ f
↓ ↓
N' ⊗[A] B ---α_D'-→ B ⊗[A] N'
-/
structure DescentHom (D D' : DescentDatum A B) where
  /-- The underlying `B`-linear map -/
  f : D.N →ₗ[B] D'.N
  /-- Compatibility with descent isomorphisms -/
  compat :
    LinearMap.lTensor B (LinearMap.restrictScalars A f) ∘ₗ
      D.α.toLinearMap =
    D'.α.toLinearMap ∘ₗ
      LinearMap.rTensor B (LinearMap.restrictScalars A f)

namespace DescentHom

variable {A B}

/-- The identity morphism of a descent datum. -/
@[simps]
noncomputable def id (D : DescentDatum A B) : DescentHom A B D D where
  f := LinearMap.id
  compat := by
    have : LinearMap.restrictScalars A (LinearMap.id : D.N →ₗ[B] D.N) = LinearMap.id := rfl
    simp [this]

/-- Composition of morphisms of descent data. -/
@[simps]
noncomputable def comp {D D' D'' : DescentDatum A B}
    (g : DescentHom A B D' D'') (h : DescentHom A B D D') :
    DescentHom A B D D'' where
  f := g.f ∘ₗ h.f
  compat := by
    -- restrictScalars distributes over composition (definitionally)
    have hrs : LinearMap.restrictScalars A (g.f ∘ₗ h.f) =
      LinearMap.restrictScalars A g.f ∘ₗ LinearMap.restrictScalars A h.f := rfl
    rw [hrs, LinearMap.lTensor_comp, LinearMap.rTensor_comp,
      LinearMap.comp_assoc, h.compat, ← LinearMap.comp_assoc, g.compat,
      LinearMap.comp_assoc]

theorem ext {D D' : DescentDatum A B} {f g : DescentHom A B D D'}
    (h : f.f = g.f) : f = g := by
  cases f; cases g; congr

end DescentHom

/-! ### Category structure

We give `DescentDatum A B` the structure of a category.
-/

-- For now we define the category structure manually rather than using
-- Mathlib's Category typeclass, to avoid universe issues.
-- We can upgrade this later.

/-! ### The base change functor

Given an `A`-module `M`, the base change `B ⊗[A] M` carries a canonical descent datum
where `α_can` swaps the `M` and `B` factors:

  `α_can : (B ⊗[A] M) ⊗[A] B ≃ₗ[A] B ⊗[A] (B ⊗[A] M)`

On pure tensors: `(b₁ ⊗ m) ⊗ b₂ ↦ b₂ ⊗ (b₁ ⊗ m)`

This is just the canonical commutativity isomorphism, viewing `B ⊗[A] M` as a single factor.
-/

section BaseChange

variable {A B}

/-- The canonical descent isomorphism for the base change `B ⊗[A] M`.

This is the composition:
  `(B ⊗[A] M) ⊗[A] B ≃ B ⊗[A] (M ⊗[A] B) ≃ ... ≃ B ⊗[A] (B ⊗[A] M)`

More directly, it's the swap `(B ⊗ M) ⊗ B ≃ B ⊗ (B ⊗ M)` that commutes the
outer `B` past `B ⊗ M` viewed as a single module.
-/
noncomputable def αCan (M : Type*) [AddCommGroup M] [Module A M] :
    (B ⊗[A] M) ⊗[A] B ≃ₗ[A] B ⊗[A] (B ⊗[A] M) :=
  TensorProduct.comm A (B ⊗[A] M) B

/-- The canonical descent isomorphism satisfies the cocycle condition.

This follows from the coherence of the symmetric monoidal structure on `A`-modules:
swapping `(B ⊗ M)` past `B` twice (once past each copy) is the same as swapping
`(B ⊗ M)` past `B ⊗ B` all at once. -/
theorem αCan_cocycle (M : Type*) [AddCommGroup M] [Module A M] :
    cocycleLHS (αCan (A := A) (B := B) M) =
      (cocycleRHS : ((B ⊗[A] M) ⊗[A] B) ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] (B ⊗[A] M)) := by
  apply LinearMap.ext
  intro z
  refine TensorProduct.induction_on z (by simp [map_zero]) ?_
    (fun x y hx hy => by simp [map_add, hx, hy])
  intro w b₃
  refine TensorProduct.induction_on w (by simp [map_zero, TensorProduct.zero_tmul]) ?_
    (fun x y hx hy => by simp [map_add, TensorProduct.add_tmul, hx, hy])
  intro v b₂
  refine TensorProduct.induction_on v (by simp [map_zero, TensorProduct.zero_tmul]) ?_
    (fun x y hx hy => by simp [map_add, TensorProduct.add_tmul, hx, hy])
  intro b₁ m
  simp only [cocycleLHS, cocycleRHS, αCan, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
    TensorProduct.comm_tmul, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul]
  rw [LinearEquiv.symm_apply_eq, TensorProduct.assoc_tmul]

/-- The base change descent datum: given an `A`-module `M`, produce the descent datum
`(B ⊗[A] M, α_can)`. -/
noncomputable def baseChangeDatum (M : Type*) [AddCommGroup M] [Module A M] :
    DescentDatum A B where
  N := B ⊗[A] M
  α := αCan M
  cocycle := αCan_cocycle M

end BaseChange

/-! ### The right adjoint: the descent functor

Given a descent datum `(N, α)`, the descended `A`-module is the equalizer

  `G(N, α) = {n ∈ N | α(n ⊗ 1) = 1 ⊗ n}`

This is the `A`-submodule of `N` that is "fixed" by the descent data.
-/

section DescentFunctor

variable {A B}

/-- The "left map" in the descent equalizer: `N → N ⊗[A] B` sending `n ↦ n ⊗ 1`. -/
noncomputable def descentLeft (N : Type*) [AddCommGroup N] [Module A N] :
    N →ₗ[A] N ⊗[A] B :=
  (TensorProduct.mk A N B).flip 1

/-- The "right map" in the descent equalizer: `N → B ⊗[A] N` sending `n ↦ 1 ⊗ n`. -/
noncomputable def descentRight (N : Type*) [AddCommGroup N] [Module A N] :
    N →ₗ[A] B ⊗[A] N :=
  TensorProduct.mk A B N 1

@[simp]
theorem descentLeft_apply {N : Type*} [AddCommGroup N] [Module A N] (n : N) :
    descentLeft (A := A) (B := B) N n = n ⊗ₜ[A] (1 : B) := by
  simp [descentLeft]

@[simp]
theorem descentRight_apply {N : Type*} [AddCommGroup N] [Module A N] (n : N) :
    descentRight (A := A) (B := B) N n = (1 : B) ⊗ₜ[A] n :=
  rfl

/-- The descended module: given a descent datum `(N, α)`, this is the `A`-submodule
of `N` consisting of elements `n` such that `α(n ⊗ 1) = 1 ⊗ n`. -/
noncomputable def descentModule (D : DescentDatum A B) : Submodule A D.N :=
  LinearMap.ker (D.α.toLinearMap ∘ₗ descentLeft D.N - descentRight D.N)

theorem mem_descentModule (D : DescentDatum A B) (n : D.N) :
    n ∈ descentModule D ↔ D.α (n ⊗ₜ[A] (1 : B)) = (1 : B) ⊗ₜ[A] n := by
  simp [descentModule, LinearMap.mem_ker, sub_eq_zero]

end DescentFunctor

/-! ### Functoriality

We show that both constructions are functorial.
-/

section Functoriality

variable {A B}

/-- The base change is functorial on morphisms: given `f : M →ₗ[A] M'`,
produce a morphism of descent data `baseChangeDatum M → baseChangeDatum M'`. -/
noncomputable def baseChangeMor {M M' : Type*}
    [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M']
    (f : M →ₗ[A] M') :
    DescentHom A B (baseChangeDatum M) (baseChangeDatum M') where
  f := LinearMap.baseChange B f
  compat := by
    apply LinearMap.ext
    intro z
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro x b₂
      refine TensorProduct.induction_on x ?_ ?_ ?_
      ·
        change
          LinearMap.lTensor B (LinearMap.restrictScalars A (LinearMap.baseChange B f))
              ((TensorProduct.comm A (B ⊗[A] M) B) (0 ⊗ₜ[A] b₂))
            =
          (TensorProduct.comm A (B ⊗[A] M') B)
            (LinearMap.rTensor B (LinearMap.restrictScalars A (LinearMap.baseChange B f))
              (0 ⊗ₜ[A] b₂))
        simp [TensorProduct.zero_tmul]
      · intro b₁ m
        change
          LinearMap.lTensor B (LinearMap.restrictScalars A (LinearMap.baseChange B f))
              ((TensorProduct.comm A (B ⊗[A] M) B) ((b₁ ⊗ₜ[A] m) ⊗ₜ[A] b₂))
            =
          (TensorProduct.comm A (B ⊗[A] M') B)
            (LinearMap.rTensor B (LinearMap.restrictScalars A (LinearMap.baseChange B f))
              ((b₁ ⊗ₜ[A] m) ⊗ₜ[A] b₂))
        simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.baseChange_tmul, TensorProduct.comm_tmul]
      · intro x y hx hy
        change
          LinearMap.lTensor B (LinearMap.restrictScalars A (LinearMap.baseChange B f))
              ((TensorProduct.comm A (B ⊗[A] M) B) ((x + y) ⊗ₜ[A] b₂))
            =
          (TensorProduct.comm A (B ⊗[A] M') B)
            (LinearMap.rTensor B (LinearMap.restrictScalars A (LinearMap.baseChange B f))
              ((x + y) ⊗ₜ[A] b₂))
        simp [TensorProduct.add_tmul, map_add]
    · intro x y hx hy
      simp [map_add, hx, hy]

/-- The descent functor is functorial on morphisms: given a morphism of descent data
`g : D → D'`, the restriction of `g.f` to the descent submodules gives a map
`descentModule D → descentModule D'`. -/
noncomputable def descentMap {D D' : DescentDatum A B}
    (g : DescentHom A B D D') :
    descentModule D →ₗ[A] descentModule D' where
  toFun := fun ⟨n, hn⟩ => ⟨g.f n, by
    rw [mem_descentModule] at hn ⊢
    have h := LinearMap.ext_iff.mp g.compat (n ⊗ₜ[A] (1 : B))
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.restrictScalars_apply,
      LinearEquiv.coe_toLinearMap] at h
    rw [hn] at h
    exact h.symm⟩
  map_add' := fun ⟨x, _⟩ ⟨y, _⟩ => by
    apply Subtype.ext
    exact map_add g.f x y
  map_smul' := fun r ⟨x, _⟩ => by
    apply Subtype.ext
    exact (LinearMap.restrictScalars A g.f).map_smul r x

end Functoriality

/-! ### Summary of Layer 1

We have defined:

1. **`DescentDatum A B`**: the type of descent data, consisting of a `B`-module with
   an `A`-linear isomorphism satisfying the cocycle condition.

2. **`DescentHom A B D D'`**: morphisms of descent data, consisting of compatible
   `B`-linear maps.

3. **`baseChangeDatum M`**: the base change functor on objects, sending `M` to
   `(B ⊗[A] M, α_can)`.

4. **`descentModule D`**: the descent functor on objects, sending `(N, α)` to the
   equalizer `{n ∈ N | α(n ⊗ 1) = 1 ⊗ n}`.

5. **`baseChangeMor f`** and **`descentMap g`**: functoriality on morphisms.

The next file (Layer 2) will:
- Package these into actual `CategoryTheory.Functor`s
- Construct the adjunction
- Prove the equivalence under `FaithfullyFlat A B`
-/

end Descent
