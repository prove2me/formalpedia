-- Prove2me | solution 1 for GlobalTheory.TorusFourier.coeff_congr_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:38:13.178166+00:00
-- url     : https://prove2.me/submissions/02d7a93b-af02-413e-9905-b19ff3d0b609

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_7d.hex_02.Thm_GlobalTheory_TorusFourier_eNeg_add
import Theorems.hex_24.hex_c5.Thm_GlobalTheory_TorusFourier_eNeg_eq_one_iff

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
theorem _root_.solution {Γ : AddSubgroup W} [Countable Γ] {D D' : Set W}
    (hD : IsAddFundamentalDomain Γ D μ) (hD' : IsAddFundamentalDomain Γ D' μ) {f : W → ℂ}
    (hf : ∀ l ∈ Γ, ∀ x, f (x + l) = f x) {χ : W →ₗ[ℝ] ℝ} (hχ : ∀ l ∈ Γ, ∃ k : ℤ, χ l = k) :
    coeff μ D f χ = coeff μ D' f χ := by
  simp only [coeff, setAverage_eq, Measure.real, hD.measure_eq hD']
  congr 1
  refine hD.setIntegral_eq hD' fun l x => ?_
  have : l +ᵥ x = x + l := add_comm _ _
  rw [this, hf l l.2, eNeg_add, (eNeg_eq_one_iff _ _).2 (hχ l l.2), mul_one]
end GlobalTheory.TorusFourier
