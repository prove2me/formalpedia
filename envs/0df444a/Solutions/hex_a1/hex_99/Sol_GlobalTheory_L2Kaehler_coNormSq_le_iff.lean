-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.coNormSq_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:17.405504+00:00
-- url     : https://prove2.me/submissions/0142d551-cc60-4f83-8c10-62046b5f531c

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_c9.hex_3b.Thm_GlobalTheory_L2Kaehler_herm_nonneg
import Theorems.hex_a1.hex_86.Thm_GlobalTheory_L2Kaehler_coNormSq_nonneg
import Theorems.hex_61.hex_f2.Thm_GlobalTheory_L2Kaehler_dual_vector
import Theorems.hex_75.hex_03.Thm_GlobalTheory_L2Kaehler_norm_pairBar_sq_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
namespace GlobalTheory.L2Kaehler
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) (v : Fin n → ℂ) {h : ℝ}
    (hh : 0 ≤ h) : coNormSq H v ≤ h ↔ ∀ ξ, ‖pairBar v ξ‖ ^ 2 ≤ h * herm H ξ := by
  refine ⟨fun hle ξ => (norm_pairBar_sq_le hH v ξ).trans
    (mul_le_mul_of_nonneg_right hle (herm_nonneg hH ξ)), fun hξ => ?_⟩
  obtain ⟨-, h2, h3⟩ := dual_vector hH v
  have := hξ (star (H⁻¹ *ᵥ star v))
  rw [h3, ← h2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  have h0 := coNormSq_nonneg hH v
  nlinarith
end GlobalTheory.L2Kaehler
