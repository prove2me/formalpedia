-- Prove2me | solution 1 for BrownOzawa.IsOperatorSystem.norm_eq_map_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:58:42.300397+00:00
-- url     : https://prove2.me/submissions/024e60c6-6db2-4dc2-bf48-56a50c51610d

import Definitions.hex_48.hex_5c.Def_BrownOzawa_OperatorSystem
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





omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma coe_one : ((hE.one : E) : A) = 1 := rfl
omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma coe_star' (x : E) : ((hE.star' x : E) : A) = star (x : A) := rfl

section

variable {ψ : E →ₗ[ℂ] ℂ} (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
include hE hψ

lemma map_one_nonneg : 0 ≤ ψ hE.one := hψ _ zero_le_one

/-- On a self-adjoint element, `ψ(h) ≤ ‖h‖ ψ(1)`. -/
lemma map_le_norm_mul (x : E) (hx : IsSelfAdjoint (x : A)) :
    ψ x ≤ (‖(x : A)‖ : ℂ) * ψ hE.one := by
  have hmem : 0 ≤ (((‖(x : A)‖ : ℂ) • hE.one - x : E) : A) := by
    have h1 : (((‖(x : A)‖ : ℂ) • hE.one - x : E) : A) = algebraMap ℝ A ‖(x : A)‖ - x := by
      simp [coe_one, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rw [h1, sub_nonneg]
    exact hx.le_algebraMap_norm_self
  have := hψ _ hmem
  rwa [map_sub, map_smul, smul_eq_mul, sub_nonneg] at this

/-- A positive functional is real on self-adjoint elements. -/
lemma im_map_eq_zero (x : E) (hx : IsSelfAdjoint (x : A)) : (ψ x).im = 0 := by
  have h1 := (Complex.le_def.mp (map_le_norm_mul hE hψ x hx)).2
  have h2 := (Complex.le_def.mp (map_one_nonneg hE hψ)).2
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at h1
  simp only [zero_im] at h2
  rw [h1, ← h2, mul_zero]

/-- `ψ(x⋆) = conj ψ(x)`. -/
lemma map_star' (x : E) : ψ (hE.star' x) = starRingEnd ℂ (ψ x) := by
  have h1 := im_map_eq_zero hE hψ (x + hE.star' x) (by
    simp [IsSelfAdjoint, add_comm])
  have h2 := im_map_eq_zero hE hψ (I • (x - hE.star' x)) (by
    simp only [IsSelfAdjoint, Submodule.coe_smul, Submodule.coe_sub, coe_star', star_smul,
      star_sub, star_star, Complex.star_def, conj_I, neg_smul, smul_sub]
    abel)
  rw [map_add, add_im] at h1
  rw [map_smul, map_sub, smul_eq_mul, mul_im, I_re, I_im, sub_re, sub_im] at h2
  apply Complex.ext
  · simp only [conj_re]; linarith
  · simp only [conj_im]; linarith

/-- The key estimate of Lemma 1.5.15: `|ψ(x)| ≤ ψ(1) ‖x‖`. -/
lemma norm_map_le (x : E) : ‖ψ x‖ ≤ (ψ hE.one).re * ‖(x : A)‖ := by
  set c := ψ x with hc
  have hre1 : 0 ≤ (ψ hE.one).re := (Complex.le_def.mp (map_one_nonneg hE hψ)).1
  rcases eq_or_ne c 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hcn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  set l : ℂ := starRingEnd ℂ c / ‖c‖ with hl
  have hl1 : ‖l‖ = 1 := by
    rw [hl, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  set y : E := l • x with hy
  have hψy : ψ y = (‖c‖ : ℂ) := by
    rw [hy, map_smul, smul_eq_mul, ← hc, hl, div_mul_eq_mul_div, Complex.conj_mul',
      pow_two, mul_div_assoc, div_self hcn, mul_one]
  set z : E := (1 / 2 : ℂ) • (y + hE.star' y) with hz
  have hzsa : IsSelfAdjoint (z : A) := by
    have : IsSelfAdjoint ((y : A) + star (y : A)) := by
      simp [IsSelfAdjoint, add_comm]
    simp only [hz, Submodule.coe_smul, Submodule.coe_add, coe_star']
    exact (show IsSelfAdjoint (1 / 2 : ℂ) by
      rw [IsSelfAdjoint, Complex.star_def, map_div₀, map_one, map_ofNat]).smul this
  have hψz : ψ z = (‖c‖ : ℂ) := by
    rw [hz, map_smul, map_add, map_star' hE hψ, hψy, Complex.conj_ofReal, smul_eq_mul]
    ring
  have hzn : ‖(z : A)‖ ≤ ‖(x : A)‖ := by
    calc ‖(z : A)‖ = ‖(1 / 2 : ℂ)‖ * ‖(y : A) + star (y : A)‖ := by
          simp only [hz, Submodule.coe_smul, Submodule.coe_add, coe_star', norm_smul]
      _ ≤ ‖(1 / 2 : ℂ)‖ * (‖(y : A)‖ + ‖star (y : A)‖) := by gcongr; exact norm_add_le _ _
      _ = ‖(y : A)‖ := by rw [norm_star]; norm_num; ring
      _ = ‖(x : A)‖ := by rw [hy, Submodule.coe_smul, norm_smul, hl1, one_mul]
  have key := (Complex.le_def.mp (map_le_norm_mul hE hψ z hzsa)).1
  rw [hψz, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at key
  calc ‖c‖ ≤ ‖(z : A)‖ * (ψ hE.one).re := key
    _ ≤ ‖(x : A)‖ * (ψ hE.one).re := by gcongr
    _ = _ := mul_comm _ _

end

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_one_le : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · simp [Subsingleton.elim (1 : A) 0]
  · rw [CStarRing.norm_one]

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
theorem solution (ψ : E →L[ℂ] ℂ) (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x) :
    (‖ψ‖ : ℂ) = ψ hE.one := by
  have hψ' : ∀ x : E, 0 ≤ (x : A) → 0 ≤ (ψ : E →ₗ[ℂ] ℂ) x := hψ
  have h1 := map_one_nonneg hE hψ'
  have him : (ψ hE.one).im = 0 := ((Complex.le_def.mp h1).2).symm
  have hle : ‖ψ‖ ≤ (ψ hE.one).re :=
    ψ.opNorm_le_bound (Complex.le_def.mp h1).1 fun x => norm_map_le hE hψ' x
  have hge : (ψ hE.one).re ≤ ‖ψ‖ := by
    calc (ψ hE.one).re ≤ ‖ψ hE.one‖ := Complex.re_le_norm _
      _ ≤ ‖ψ‖ * ‖(hE.one : E)‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * 1 := by
          gcongr
          exact norm_one_le
      _ = ‖ψ‖ := mul_one _
  apply Complex.ext
  · simp [le_antisymm hle hge]
  · simp [him]
