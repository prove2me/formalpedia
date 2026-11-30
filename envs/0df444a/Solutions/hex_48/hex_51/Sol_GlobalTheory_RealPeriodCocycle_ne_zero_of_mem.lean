-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.ne_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:44:56.540906+00:00
-- url     : https://prove2.me/submissions/ed5ad830-2efd-48f6-b7a9-0978ef40cd0a

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_54.hex_61.Thm_GlobalTheory_RealPeriodCocycle_radius_pos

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
theorem _root_.solution (n : ℕ) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) ((2 * n + 1) * π)) :
    w - 0 ≠ 0 := by
  intro h
  rw [sub_zero] at h
  have := radius_pos n
  rw [h] at hw
  simp only [mem_sphere_iff_norm, sub_self, norm_zero] at hw
  linarith
end GlobalTheory.RealPeriodCocycle
