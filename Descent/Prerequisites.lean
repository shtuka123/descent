/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Faithfully Flat Descent: Algebraic Prerequisites (Layer 0)

Given a commutative ring `A`, a commutative `A`-algebra `B`, we set up the tensor product
infrastructure needed for faithfully flat descent.

## Main definitions

### Cosimplicial structure maps

* `Descent.δ₀` : `B →ₐ[A] B ⊗[A] B`, the map `b ↦ b ⊗ 1`
* `Descent.δ₁` : `B →ₐ[A] B ⊗[A] B`, the map `b ↦ 1 ⊗ b`
* `Descent.d₀` : `B ⊗[A] B →ₐ[A] (B ⊗[A] B) ⊗[A] B`, the map `x ↦ x ⊗ 1`
* `Descent.d₁` : `B ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] B`, the map `b₁ ⊗ b₂ ↦ (b₁ ⊗ 1) ⊗ b₂`
* `Descent.d₂` : `B ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] B`, the map `b₁ ⊗ b₂ ↦ (1 ⊗ b₁) ⊗ b₂`

### Module operations

* `Descent.unitMap` : `M →ₗ[A] B ⊗[A] M`, the map `m ↦ 1 ⊗ m` (unit of adjunction)
* `Descent.descentSubmodule` : the submodule of `N` fixed by descent data

## References

* [Bourbaki, *Algèbre Commutative*, Ch. I §3]
* [Waterhouse, *Introduction to Affine Group Schemes*, Ch. 17]
-/

open TensorProduct Algebra.TensorProduct

universe u v

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

namespace Descent

/-! ### Abbreviations for iterated tensor products

We use `B ⊗[A] B` for the double tensor product and
`(B ⊗[A] B) ⊗[A] B` for the triple tensor product. The triple tensor product
also has a right-associated form `B ⊗[A] (B ⊗[A] B)`, related to the left-associated
form by `TensorProduct.assoc`.
-/

/-- Notation: the double tensor product `B ⊗_A B`. -/
abbrev BB := B ⊗[A] B

/-- Notation: the triple tensor product `(B ⊗_A B) ⊗_A B`. -/
abbrev BBB := (B ⊗[A] B) ⊗[A] B

/-! ### Level 1: Cosimplicial structure maps B → B ⊗_A B

The two face maps are:
- `δ₀(b) = b ⊗ 1` (left inclusion)
- `δ₁(b) = 1 ⊗ b` (right inclusion)
-/

/-- The face map `δ₀ : B → B ⊗[A] B` sending `b ↦ b ⊗ 1`. -/
noncomputable def δ₀ : B →ₐ[A] B ⊗[A] B :=
  Algebra.TensorProduct.includeLeft

/-- The face map `δ₁ : B → B ⊗[A] B` sending `b ↦ 1 ⊗ b`. -/
noncomputable def δ₁ : B →ₐ[A] B ⊗[A] B :=
  Algebra.TensorProduct.includeRight

@[simp]
theorem δ₀_apply (b : B) : δ₀ A B b = b ⊗ₜ[A] 1 :=
  Algebra.TensorProduct.includeLeft_apply b

@[simp]
theorem δ₁_apply (b : B) : δ₁ A B b = 1 ⊗ₜ[A] b :=
  Algebra.TensorProduct.includeRight_apply b

/-! ### Level 2: Cosimplicial structure maps B ⊗_A B → (B ⊗_A B) ⊗_A B

The three face maps are:
- `d₀(b₁ ⊗ b₂) = (b₁ ⊗ b₂) ⊗ 1` (insert 1 on the right)
- `d₁(b₁ ⊗ b₂) = (b₁ ⊗ 1) ⊗ b₂` (insert 1 in the middle)
- `d₂(b₁ ⊗ b₂) = (1 ⊗ b₁) ⊗ b₂` (insert 1 on the left)
-/

/-- The face map `d₀ : B ⊗[A] B → (B ⊗[A] B) ⊗[A] B` sending `x ↦ x ⊗ 1`.
This is an algebra map. -/
noncomputable def d₀ : B ⊗[A] B →ₐ[A] (B ⊗[A] B) ⊗[A] B :=
  Algebra.TensorProduct.includeLeft

/-- The face map `d₁ : B ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] B` sending
`b₁ ⊗ b₂ ↦ (b₁ ⊗ 1) ⊗ b₂`.

This is the tensor product of `includeLeft : B →ₐ[A] B ⊗[A] B` with `id : B → B`. -/
noncomputable def d₁ : B ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] B :=
  TensorProduct.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toLinearMap
    LinearMap.id

/-- The face map `d₂ : B ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] B` sending
`b₁ ⊗ b₂ ↦ (1 ⊗ b₁) ⊗ b₂`.

This is the tensor product of `includeRight : B →ₐ[A] B ⊗[A] B` with `id : B → B`. -/
noncomputable def d₂ : B ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] B :=
  TensorProduct.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toLinearMap
    LinearMap.id

@[simp]
theorem d₀_tmul (b₁ b₂ : B) :
    d₀ A B (b₁ ⊗ₜ[A] b₂) = (b₁ ⊗ₜ[A] b₂) ⊗ₜ[A] (1 : B) :=
  Algebra.TensorProduct.includeLeft_apply _

@[simp]
theorem d₁_tmul (b₁ b₂ : B) :
    d₁ A B (b₁ ⊗ₜ[A] b₂) = (b₁ ⊗ₜ[A] (1 : B)) ⊗ₜ[A] b₂ := by
  simp [d₁, TensorProduct.map_tmul]

@[simp]
theorem d₂_tmul (b₁ b₂ : B) :
    d₂ A B (b₁ ⊗ₜ[A] b₂) = ((1 : B) ⊗ₜ[A] b₁) ⊗ₜ[A] b₂ := by
  simp [d₂, TensorProduct.map_tmul]

/-! ### The multiplication (degeneracy) map

The multiplication map `μ : B ⊗[A] B → B` sending `b₁ ⊗ b₂ ↦ b₁ * b₂`
is the counit of the Amitsur conerve. -/

/-- The multiplication map `B ⊗[A] B →ₐ[A] B` sending `b₁ ⊗ b₂ ↦ b₁ * b₂`. -/
noncomputable def mul : B ⊗[A] B →ₐ[A] B :=
  Algebra.TensorProduct.lmul' (R := A)

@[simp]
theorem mul_tmul (b₁ b₂ : B) : mul A B (b₁ ⊗ₜ[A] b₂) = b₁ * b₂ :=
  Algebra.TensorProduct.lmul'_apply_tmul b₁ b₂

/-! ### The unit map for modules

For any `A`-module `M`, the map `m ↦ 1 ⊗ m : M → B ⊗[A] M` is the unit of the
base change adjunction. -/

/-- The unit map `M →ₗ[A] B ⊗[A] M` sending `m ↦ 1 ⊗ m`. -/
noncomputable def unitMap (M : Type*) [AddCommGroup M] [Module A M] :
    M →ₗ[A] B ⊗[A] M :=
  TensorProduct.mk A B M 1

@[simp]
theorem unitMap_apply (M : Type*) [AddCommGroup M] [Module A M] (m : M) :
    unitMap A B M m = (1 : B) ⊗ₜ[A] m :=
  rfl

/-! ### The two parallel maps in the Amitsur complex

For a `B`-module `N`, the equalizer defining the descent is
`eq(η₁, η₂ : N ⇉ B ⊗[A] N)` where:
- `η₁(n) = 1 ⊗ n`
- `η₂(n) = α(n ⊗ 1)` (using the descent isomorphism α)

For the base change `N = B ⊗[A] M`, the two maps `B ⊗[A] M ⇉ B ⊗[A] B ⊗[A] M`
come from the two algebra maps `B → B ⊗[A] B`.
-/

/-- The left map in the Amitsur equalizer for the base change:
`B ⊗[A] M → (B ⊗[A] B) ⊗[A] M` sending `b ⊗ m ↦ (b ⊗ 1) ⊗ m`.

This is `δ₀ ⊗ id`. -/
noncomputable def amitsurLeft (M : Type*) [AddCommGroup M] [Module A M] :
    B ⊗[A] M →ₗ[A] (B ⊗[A] B) ⊗[A] M :=
  TensorProduct.map (δ₀ A B).toLinearMap LinearMap.id

/-- The right map in the Amitsur equalizer for the base change:
`B ⊗[A] M → (B ⊗[A] B) ⊗[A] M` sending `b ⊗ m ↦ (1 ⊗ b) ⊗ m`.

This is `δ₁ ⊗ id`. -/
noncomputable def amitsurRight (M : Type*) [AddCommGroup M] [Module A M] :
    B ⊗[A] M →ₗ[A] (B ⊗[A] B) ⊗[A] M :=
  TensorProduct.map (δ₁ A B).toLinearMap LinearMap.id

@[simp]
theorem amitsurLeft_tmul (M : Type*) [AddCommGroup M] [Module A M] (b : B) (m : M) :
    amitsurLeft A B M (b ⊗ₜ[A] m) = (b ⊗ₜ[A] (1 : B)) ⊗ₜ[A] m := by
  simp [amitsurLeft, TensorProduct.map_tmul]

@[simp]
theorem amitsurRight_tmul (M : Type*) [AddCommGroup M] [Module A M] (b : B) (m : M) :
    amitsurRight A B M (b ⊗ₜ[A] m) = ((1 : B) ⊗ₜ[A] b) ⊗ₜ[A] m := by
  simp [amitsurRight, TensorProduct.map_tmul]

/-! ### The descent submodule (equalizer)

Given a `B`-module `N` and a descent isomorphism `α : N ⊗[A] B ≃ₗ[?] B ⊗[A] N`,
the descended `A`-module is the equalizer

  `{n ∈ N | α(n ⊗ 1) = 1 ⊗ n}`

For the base change case `N = B ⊗[A] M`, this recovers `M` (up to canonical iso).
-/

/-- The equalizer submodule for descent: given two `A`-linear maps `f g : N → P`,
this is the kernel of `f - g`, i.e., `{n ∈ N | f(n) = g(n)}`. -/
def equalizer {N P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (f g : N →ₗ[A] P) : Submodule A N :=
  LinearMap.ker (f - g)

theorem mem_equalizer {N P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (f g : N →ₗ[A] P) (n : N) :
    n ∈ equalizer A f g ↔ f n = g n := by
  simp [equalizer, LinearMap.mem_ker, sub_eq_zero]

/-! ### The Amitsur complex exactness

The key input from faithful flatness is that the sequence

  `0 → M → B ⊗[A] M ⇉ (B ⊗[A] B) ⊗[A] M`

is exact, where the first map is `m ↦ 1 ⊗ m` and the double arrows are
`δ₀ ⊗ id` and `δ₁ ⊗ id`.

Equivalently, `M ≅ equalizer(δ₀ ⊗ id, δ₁ ⊗ id)` as `A`-modules.
-/

/-- The Amitsur equalizer for base change: this is the submodule of `B ⊗[A] M` consisting
of elements `x` such that `(δ₀ ⊗ id)(x) = (δ₁ ⊗ id)(x)` in `(B ⊗[A] B) ⊗[A] M`. -/
noncomputable def amitsurEqualizer (M : Type*) [AddCommGroup M] [Module A M] :
    Submodule A (B ⊗[A] M) :=
  equalizer A (amitsurLeft A B M) (amitsurRight A B M)

theorem mem_amitsurEqualizer (M : Type*) [AddCommGroup M] [Module A M]
    (x : B ⊗[A] M) :
    x ∈ amitsurEqualizer A B M ↔
      amitsurLeft A B M x = amitsurRight A B M x :=
  mem_equalizer A _ _ x

/-- The unit map `M → B ⊗[A] M` lands in the Amitsur equalizer. -/
theorem unitMap_mem_amitsurEqualizer (M : Type*) [AddCommGroup M] [Module A M]
    (m : M) : unitMap A B M m ∈ amitsurEqualizer A B M := by
  rw [mem_amitsurEqualizer]
  simp [unitMap_apply, amitsurLeft_tmul, amitsurRight_tmul]

/-- The unit map, corestricted to the Amitsur equalizer. -/
noncomputable def unitMapRestricted (M : Type*) [AddCommGroup M] [Module A M] :
    M →ₗ[A] amitsurEqualizer A B M :=
  LinearMap.codRestrict (amitsurEqualizer A B M) (unitMap A B M)
    (unitMap_mem_amitsurEqualizer A B M)

/-- **Amitsur exactness**: When `B` is faithfully flat over `A`, the restricted unit map
`M → amitsurEqualizer A B M` is a linear equivalence.

This is the key consequence of faithful flatness for descent. -/
noncomputable def amitsurEquiv (M : Type*) [AddCommGroup M] [Module A M]
    [Module.FaithfullyFlat A B] :
    M ≃ₗ[A] amitsurEqualizer A B M := by
  apply LinearEquiv.ofBijective (unitMapRestricted A B M)
  constructor
  · -- Injectivity: if 1 ⊗ m is in the equalizer and equals 0, then m = 0
    intro x y hxy
    have h := Subtype.ext_iff.mp hxy
    simp only [unitMapRestricted, unitMap, LinearMap.codRestrict_apply] at h
    exact Module.FaithfullyFlat.tensorProduct_mk_injective M h
  · -- Surjectivity: every element of the equalizer is of the form 1 ⊗ m
    -- This is the exactness of the Amitsur complex, the key consequence
    -- of faithful flatness. The proof uses:
    -- 1. The sequence 0 → A → B ⇉ B ⊗_A B is exact (faithfully flat)
    -- 2. Tensoring with M preserves exactness (flatness of B)
    sorry

/-! ### Associativity and commutativity infrastructure

We record the key isomorphisms relating different tensor product associations.
These are used to state the cocycle condition.
-/

/-- The associator `(B ⊗[A] B) ⊗[A] B ≃ₗ[A] B ⊗[A] (B ⊗[A] B)`. -/
noncomputable def assocBBB : (B ⊗[A] B) ⊗[A] B ≃ₗ[A] B ⊗[A] (B ⊗[A] B) :=
  TensorProduct.assoc A B B B

/-- The swap map `B ⊗[A] B ≃ₗ[A] B ⊗[A] B` exchanging the two factors.
This is also an algebra isomorphism. -/
noncomputable def swap : B ⊗[A] B ≃ₗ[A] B ⊗[A] B :=
  TensorProduct.comm A B B

@[simp]
theorem swap_tmul (b₁ b₂ : B) : swap A B (b₁ ⊗ₜ[A] b₂) = b₂ ⊗ₜ[A] b₁ := by
  simpa [swap] using (TensorProduct.comm_tmul A B B b₁ b₂)

@[simp]
theorem swap_swap : (swap A B).trans (swap A B) = LinearEquiv.refl A (B ⊗[A] B) := by
  simpa [swap] using (TensorProduct.comm_trans_comm A B B)

/-! ### The swap as an algebra isomorphism

The swap map on `B ⊗[A] B` is also an `A`-algebra automorphism.
-/

/-- The swap as an algebra isomorphism `B ⊗[A] B ≃ₐ[A] B ⊗[A] B`. -/
noncomputable def swapAlg : B ⊗[A] B ≃ₐ[A] B ⊗[A] B :=
  Algebra.TensorProduct.comm A B B

/-! ### Base change of linear maps

For a `B`-module `N` and `A`-linear map `f`, we can base change to get a map on
tensor products. Mathlib provides `LinearMap.baseChange` for this.
-/

/-- Base change of an `A`-linear map: given `f : M →ₗ[A] N`,
produces `id_B ⊗ f : B ⊗[A] M →ₗ[B] B ⊗[A] N`. -/
noncomputable def baseChangeMap {M N : Type*}
    [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) : B ⊗[A] M →ₗ[B] B ⊗[A] N :=
  LinearMap.baseChange B f

/-! ### Summary

At this point we have:

1. **Cosimplicial structure**: `δ₀`, `δ₁` (level 1) and `d₀`, `d₁`, `d₂` (level 2)
2. **Multiplication**: `mul : B ⊗[A] B → B`
3. **Unit map**: `unitMap : M → B ⊗[A] M`
4. **Amitsur equalizer**: `amitsurEqualizer A B M` with its characterization
5. **Key equivalence** (sorry'd): `amitsurEquiv` from faithful flatness
6. **Associativity/commutativity**: `assocBBB`, `swap`, `swapAlg`

The next file (Layer 1) will define descent data using these building blocks.
-/

end Descent
