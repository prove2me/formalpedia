-- Prove2me | solution 1 for BOLDSelect.Balance.rateD_nonneg_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:35:59.823009+00:00
-- url     : https://prove2.me/submissions/fa49d968-9ebb-4f4b-9a54-b2a8617a6f2d

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_ca.hex_d5.Thm_BOLDSelect_Balance_rateD_self_eq_zero
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom

open MeasureTheory Filter Topology Set
open BOLDSelect.Balance
open scoped ENNReal

namespace BOLDSelect.Balance.Aux

end BOLDSelect.Balance.Aux

open BOLDSelect.Balance BOLDSelect.Balance.Aux

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hint : Integrable id (Fam x θ))
    (hmean : ∫ t, t ∂(Fam x θ) = θ) (u : ℝ) (hu : θ ≤ u)
    (hdom : ∀ v ∈ Icc θ u, (v, θ) ∈ effDom Fam x) : 0 ≤ rateD Fam x u θ := by
  rcases hu.eq_or_lt with rfl | hlt
  · rw [rateD_self_eq_zero Fam x θ hP hint hmean]
  have hfin : ∀ v ∈ Icc θ u, rateI Fam x v θ ≠ ⊤ := fun v hv => interior_subset (hdom v hv)
  have hconv := rateI_toReal_convexOn Fam x θ hP (Icc θ u) (convex_Icc θ u) hfin
  have hd := rateI_differentiableAt_of_mem_effDom Fam x u θ hP (hdom u ⟨hu, le_rfl⟩)
  have := hconv.slope_le_deriv ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hlt hd
  unfold rateD
  refine le_trans ?_ this
  rw [slope_def_field, rateI_self_eq_zero Fam x θ hP hint hmean, EReal.toReal_zero]
  apply div_nonneg
  · linarith [EReal.toReal_nonneg (rateI_nonneg Fam x u θ hP)]
  · linarith

