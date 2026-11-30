-- Prove2me | solution 1 for QEC.Distillation.PhaseRetry.certificateFailureTail_twelve_tends_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T14:02:10.498137+00:00
-- url     : https://prove2.me/submissions/2255d50b-deb6-4ec1-86e4-19075e83190d

import Mathlib.Probability.Distributions.Uniform
import Definitions.hex_4b.hex_65.Def_QEC_Distillation_Injection_PhaseRetry

set_option autoImplicit false
open QEC
open QEC.Distillation
open QEC.Distillation.PhaseRetry
noncomputable section
namespace QEC.Distillation.PhaseRetry
theorem _root_.solution :
    AlmostSureTargetHit (certificateFailureTail 12) := by
  change Filter.Tendsto
    (fun blocks : Nat => (1 - ((2 : Real)⁻¹) ^ 12) ^ blocks)
    Filter.atTop (nhds 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
end QEC.Distillation.PhaseRetry
