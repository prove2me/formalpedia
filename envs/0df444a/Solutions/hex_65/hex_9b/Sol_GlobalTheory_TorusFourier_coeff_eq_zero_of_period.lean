-- Prove2me | solution 1 for GlobalTheory.TorusFourier.coeff_eq_zero_of_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:55:50.710283+00:00
-- url     : https://prove2.me/submissions/45f029c6-820e-4c13-9224-c882fdf330bc

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_24.hex_c5.Thm_GlobalTheory_TorusFourier_eNeg_eq_one_iff
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_TorusFourier_eNeg_neg_mul
import Theorems.hex_1a.hex_7b.Thm_GlobalTheory_TorusFourier_coeff_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
namespace GlobalTheory.TorusFourier
theorem _root_.solution {Γ : AddSubgroup W} [Countable Γ] {D : Set W}
    (hD : IsAddFundamentalDomain Γ D μ) {f : W → ℂ}
    (hf : ∀ l ∈ Γ, ∀ x, f (x + l) = f x) {χ : W →ₗ[ℝ] ℝ} (hχ : ∀ l ∈ Γ, ∃ k : ℤ, χ l = k)
    {a : W} (ha : ∀ x, f (x + a) = f x) (hχa : ¬ ∃ k : ℤ, χ a = k) : coeff μ D f χ = 0 := by
  have h := coeff_translate hD hf hχ a
  simp only [ha] at h
  have h1 : eNeg χ a ≠ 1 := fun h => hχa ((eNeg_eq_one_iff _ _).1 h)
  have h2 : (eNeg χ a - 1) * coeff μ D f χ = 0 := by
    have h3 := eNeg_neg_mul χ a
    change coeff μ D f χ = _ at h
    linear_combination (eNeg χ a) * h + (coeff μ D f χ) * h3
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h1)
end GlobalTheory.TorusFourier
