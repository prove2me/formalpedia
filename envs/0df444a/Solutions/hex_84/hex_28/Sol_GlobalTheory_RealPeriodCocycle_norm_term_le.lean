-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.norm_term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:40.584383+00:00
-- url     : https://prove2.me/submissions/2797d253-5f17-416b-8f8b-638ebb376c67

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_e9.hex_2b.Thm_GlobalTheory_RealPeriodCocycle_norm_hurwitz_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle
namespace GlobalTheory.RealPeriodCocycle
theorem _root_.solution {α : ℂ → ℂ} (hα : Differentiable ℂ α) {S C : ℝ}
    (hC : ∀ ζ ∈ Metric.sphere (0 : ℂ) (2 * Real.exp (2 * π * S)), ‖α ζ‖ ≤ C) (n : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ S) :
    ‖iteratedDeriv n α 0 * hurwitz n z‖ ≤ C * (2 * Real.exp (π * S)) * (1 / 2) ^ n := by
  have hR : 0 < 2 * Real.exp (2 * π * S) := by positivity
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    hα.diffContOnCl hC
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC _ (circleMap_mem_sphere 0 hR.le 0))
  have h2 := norm_hurwitz_le n hz
  rw [norm_mul]
  calc _ ≤ (n.factorial * C / (2 * Real.exp (2 * π * S)) ^ n) * ‖hurwitz n z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = (C / (2 * Real.exp (2 * π * S)) ^ n) * (n.factorial * ‖hurwitz n z‖) := by ring
    _ ≤ (C / (2 * Real.exp (2 * π * S)) ^ n) *
        (2 * Real.exp (π * S) * Real.exp (2 * π * S) ^ n) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [mul_pow, one_div, inv_pow]; field_simp
end GlobalTheory.RealPeriodCocycle
