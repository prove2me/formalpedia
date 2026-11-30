-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.rpow_ge_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:58:37.426139+00:00
-- url     : https://prove2.me/submissions/bea5ad3c-22e7-4e81-91e2-827fa0644746

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_de.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupremumAIsMajorant
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution {x t : ℝ} (hx : 3 ≤ x) (ht : 1 ≤ t) : t * x ≤ x ^ t := by
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have h1 : x ^ t = x * x ^ (t - 1) := by
    conv_lhs => rw [show t = 1 + (t - 1) by ring]
    rw [Real.rpow_add hx0, Real.rpow_one]
  have h2 : t ≤ x ^ (t - 1) := by
    rw [Real.rpow_def_of_pos hx0]
    have := Real.add_one_le_exp (Real.log x * (t - 1))
    nlinarith
  rw [h1]
  nlinarith
end Formalism.L2.SG.Pf.CarrierSz
