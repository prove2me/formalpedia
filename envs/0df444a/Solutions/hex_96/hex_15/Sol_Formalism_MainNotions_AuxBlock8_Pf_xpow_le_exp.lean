-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.xpow_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:11:42.448057+00:00
-- url     : https://prove2.me/submissions/0bfc8dd7-bbdc-429c-beb7-ed76d595d0d4

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (x N y : ℝ) (hx : 0 < x) (h : N * Real.log x ≤ y) : x ^ N ≤ Real.exp y := by
  rw [Real.rpow_def_of_pos hx]
  exact Real.exp_le_exp.2 (by linarith [mul_comm N (Real.log x)])
end Formalism.MainNotions.AuxBlock8.Pf
