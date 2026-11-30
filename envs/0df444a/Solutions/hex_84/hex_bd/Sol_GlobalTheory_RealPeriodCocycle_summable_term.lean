-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.summable_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:52:21.103565+00:00
-- url     : https://prove2.me/submissions/8626843e-e9e3-44b9-8c13-9e4eac6bcc44

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_84.hex_28.Thm_GlobalTheory_RealPeriodCocycle_norm_term_le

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
theorem _root_.solution {α : ℂ → ℂ} (hα : Differentiable ℂ α) (z : ℂ) :
    Summable fun n : ℕ => iteratedDeriv n α 0 * hurwitz n z := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) (2 * Real.exp (2 * π * ‖z‖))).exists_bound_of_continuousOn
    hα.continuous.continuousOn
  exact Summable.of_norm_bounded (summable_geometric_two.mul_left _)
    fun n => norm_term_le hα hC n le_rfl
end GlobalTheory.RealPeriodCocycle
