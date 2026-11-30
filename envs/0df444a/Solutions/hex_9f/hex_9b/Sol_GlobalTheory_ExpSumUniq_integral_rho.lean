-- Prove2me | solution 1 for GlobalTheory.ExpSumUniq.integral_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:42:20.143961+00:00
-- url     : https://prove2.me/submissions/e467f315-9b96-4680-a266-564c0c9bb185

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq
namespace GlobalTheory.ExpSumUniq
theorem _root_.solution {R : ℝ} (hR : 0 < R) (f : ℝ → ℂ) :
    ∫ s, f s ∂(rho R) = (R⁻¹ : ℂ) * ∫ s in (0:ℝ)..R, f s := by
  rw [rho, integral_smul_measure, intervalIntegral.integral_of_le hR.le, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hR.le, Complex.real_smul]
  push_cast; rfl
end GlobalTheory.ExpSumUniq
