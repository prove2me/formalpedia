-- Prove2me | solution 1 for BrownOzawa.IsOperatorSystem.exists_cp_extension
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T08:05:13.975268+00:00
-- url     : https://prove2.me/submissions/4ab587c4-371e-45c1-8a44-3fbd0ffe80ce

import Definitions.hex_48.hex_5c.Def_BrownOzawa_OperatorSystem
import Theorems.hex_2d.hex_2b.Thm_BrownOzawa_IsOperatorSystem_exists_positive_extension
import Theorems.hex_ce.hex_51.Thm_BrownOzawa_cstarMatrix_nonneg_iff
import Theorems.hex_36.hex_05.Thm_BrownOzawa_exists_cp_iff_hat_nonneg
import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Mathlib

/-!
# Positive maps on operator systems (Brown–Ozawa, Lemma 1.5.15 and Corollary 1.5.16)

An *operator subsystem* of a unital C⋆-algebra `A` is a self-adjoint subspace `E ⊆ A` containing
the unit.

* `BrownOzawa.IsOperatorSystem.norm_eq_map_one` (**Lemma 1.5.15**): a positive linear functional
  `ψ : E → ℂ` has `‖ψ‖ = ψ(1)`, and `norm_eq_extension_nonneg`: any norm-preserving extension
  of `ψ` to `A` is positive.
* `BrownOzawa.IsOperatorSystem.exists_positive_extension` (Krein's extension theorem): every
  positive functional on `E` extends to a positive functional on `A`.
* `BrownOzawa.IsOperatorSystem.exists_cp_extension` (**Corollary 1.5.16**): every completely
  positive map `φ : E → Mₙ(ℂ)` extends to a completely positive map `A → Mₙ(ℂ)`.

The proofs follow the book. For 1.5.15: a positive functional takes real values on self-adjoint
elements (`h = ‖h‖ 1 - (‖h‖ 1 - h)`), hence satisfies `ψ(x⋆) = conj ψ(x)`; after rotating `x`
by a unimodular scalar, `|ψ(x)| = ψ((x + x⋆)/2) ≤ ψ(1) ‖x‖`. For 1.5.16: `φ̂` is positive on the
operator system `Mₙ(E) ⊆ Mₙ(A)`, extends by Krein's theorem to a positive functional `F` on
`Mₙ(A)`, and `F = ψ̂` for the map `ψ(a)ᵢⱼ = F(a eᵢⱼ)`, which is completely positive by
Proposition 1.5.14.
-/

open scoped ComplexOrder CStarAlgebra MatrixOrder
open Complex

noncomputable section

namespace BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]



namespace IsOperatorSystem

variable {E : Submodule ℂ A} (hE : IsOperatorSystem E)








section

variable {ψ : E →ₗ[ℂ] ℂ} (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
include hE hψ











end













/-! ### Corollary 1.5.16 -/

section

variable {m : ℕ}





include hE in
lemma isOperatorSystem_matrices : IsOperatorSystem (matrices E m) where
  one_mem i j := by
    rw [CStarMatrix.one_apply]
    split_ifs
    · exact hE.one_mem
    · exact E.zero_mem
  star_mem {X} hX i j := by
    rw [CStarMatrix.star_apply]
    exact hE.star_mem (hX j i)



omit [PartialOrder A] [StarOrderedRing A] in
lemma hatOn_apply (φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) (X : matrices E m) :
    hatOn φ X = ∑ i, ∑ j, φ ⟨(X : CStarMatrix (Fin m) (Fin m) A) i j, X.2 i j⟩ i j := rfl

/-- `φ̂` is positive on `Mₘ(E)` when `φ` is completely positive. -/
lemma hatOn_nonneg {φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ} (hφ : IsCompletelyPositiveOn φ)
    (X : matrices E m) (hX : 0 ≤ (X : CStarMatrix (Fin m) (Fin m) A)) : 0 ≤ hatOn φ X := by
  have h := (cstarMatrix_nonneg_iff _).mp (hφ m X X.2 hX) (fun p i => if p = i then 1 else 0)
  convert h using 1
  simp [hatOn_apply]
  rfl



omit [PartialOrder A] [StarOrderedRing A] in
lemma unitL_apply (i j p q : Fin m) (a : A) :
    unitL i j a p q = if p = i ∧ q = j then a else 0 := rfl

omit [PartialOrder A] [StarOrderedRing A] in
lemma eq_sum_unitL (X : CStarMatrix (Fin m) (Fin m) A) : X = ∑ i, ∑ j, unitL i j (X i j) := by
  refine CStarMatrix.ext fun p q => ?_
  simp only [CStarMatrix.sum_apply', unitL_apply]
  rw [Finset.sum_eq_single p (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp



omit [PartialOrder A] [StarOrderedRing A] in
lemma hat_ofFunctional (F : CStarMatrix (Fin m) (Fin m) A →ₗ[ℂ] ℂ)
    (X : CStarMatrix (Fin m) (Fin m) A) : hat (ofFunctional F) X = F X := by
  conv_rhs => rw [eq_sum_unitL X]
  simp only [map_sum]
  rfl

end
end IsOperatorSystem
end BrownOzawa
end

/-!
# Positive maps on operator systems (Brown–Ozawa, Lemma 1.5.15 and Corollary 1.5.16)

An *operator subsystem* of a unital C⋆-algebra `A` is a self-adjoint subspace `E ⊆ A` containing
the unit.

* `BrownOzawa.IsOperatorSystem.norm_eq_map_one` (**Lemma 1.5.15**): a positive linear functional
  `ψ : E → ℂ` has `‖ψ‖ = ψ(1)`, and `norm_eq_extension_nonneg`: any norm-preserving extension
  of `ψ` to `A` is positive.
* `BrownOzawa.IsOperatorSystem.exists_positive_extension` (Krein's extension theorem): every
  positive functional on `E` extends to a positive functional on `A`.
* `BrownOzawa.IsOperatorSystem.exists_cp_extension` (**Corollary 1.5.16**): every completely
  positive map `φ : E → Mₙ(ℂ)` extends to a completely positive map `A → Mₙ(ℂ)`.

The proofs follow the book. For 1.5.15: a positive functional takes real values on self-adjoint
elements (`h = ‖h‖ 1 - (‖h‖ 1 - h)`), hence satisfies `ψ(x⋆) = conj ψ(x)`; after rotating `x`
by a unimodular scalar, `|ψ(x)| = ψ((x + x⋆)/2) ≤ ψ(1) ‖x‖`. For 1.5.16: `φ̂` is positive on the
operator system `Mₙ(E) ⊆ Mₙ(A)`, extends by Krein's theorem to a positive functional `F` on
`Mₙ(A)`, and `F = ψ̂` for the map `ψ(a)ᵢⱼ = F(a eᵢⱼ)`, which is completely positive by
Proposition 1.5.14.
-/

open scoped ComplexOrder CStarAlgebra MatrixOrder
open Complex

noncomputable section

section
open BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section
open BrownOzawa.IsOperatorSystem

variable {E : Submodule ℂ A} (hE : IsOperatorSystem E)

section

variable {ψ : E →ₗ[ℂ] ℂ} (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
include hE hψ

end

/-! ### Corollary 1.5.16 -/

section

variable {m : ℕ}
include hE
theorem solution (φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ)
    (hφ : IsCompletelyPositiveOn φ) :
    ∃ Φ : A →CP CStarMatrix (Fin m) (Fin m) ℂ, ∀ x : E, Φ x = φ x := by
  obtain ⟨F, hF, hFpos⟩ := (isOperatorSystem_matrices (m := m) hE).exists_positive_extension
    (hatOn φ) (hatOn_nonneg hφ)
  obtain ⟨Φ, hΦ⟩ := (exists_cp_iff_hat_nonneg (A := A) (n := Fin m)
    (ofFunctional (F : CStarMatrix (Fin m) (Fin m) A →ₗ[ℂ] ℂ))).mpr
    fun X hX => by rw [hat_ofFunctional]; exact hFpos X hX
  refine ⟨Φ, fun x => CStarMatrix.ext fun i j => ?_⟩
  have hmem : unitL i j (x : A) ∈ matrices E m := fun p q => by
    rw [unitL_apply]; split_ifs
    · exact x.2
    · exact E.zero_mem
  have h1 : Φ x i j = hatOn φ ⟨unitL i j (x : A), hmem⟩ := by
    rw [← hF]
    change Φ.toLinearMap x i j = _
    rw [hΦ]
    rfl
  rw [h1, hatOn_apply]
  have h2 : ∀ p q, φ ⟨unitL i j (x : A) p q, hmem p q⟩ p q =
      if p = i ∧ q = j then φ x i j else 0 := by
    intro p q
    by_cases h : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [unitL_apply]
    · have : (⟨unitL i j (x : A) p q, hmem p q⟩ : E) = 0 := Subtype.ext (by simp [unitL_apply, h])
      rw [this, map_zero]
      simp [h, CStarMatrix.zero_apply]
  simp only [h2]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp
