-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.circleIntegrable_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:34.054733+00:00
-- url     : https://prove2.me/submissions/c947e64e-2e1e-45b0-a757-8860fb8298b1

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_54.hex_61.Thm_GlobalTheory_RealPeriodCocycle_radius_pos
import Theorems.hex_89.hex_bf.Thm_GlobalTheory_RealPeriodCocycle_exp_sub_one_ne
import Theorems.hex_48.hex_51.Thm_GlobalTheory_RealPeriodCocycle_ne_zero_of_mem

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
theorem _root_.solution (n : ℕ) (z : ℂ) : CircleIntegrable (fun w : ℂ =>
    (1 / (w - 0) ^ (n + 1)) • (Complex.exp (w * z) / (Complex.exp w - 1))) 0
      ((2 * n + 1) * π) := by
  apply ContinuousOn.circleIntegrable (radius_pos n).le
  simp only [smul_eq_mul]
  refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun w hw => pow_ne_zero _ (ne_zero_of_mem n hw)) (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun w hw => exp_sub_one_ne n hw)
end GlobalTheory.RealPeriodCocycle
