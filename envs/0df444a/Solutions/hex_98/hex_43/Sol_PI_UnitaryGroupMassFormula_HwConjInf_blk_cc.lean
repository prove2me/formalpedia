-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.blk_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:35:42.523847+00:00
-- url     : https://prove2.me/submissions/17ce1129-a021-4c17-a849-267f2128ca77

import Mathlib
import Definitions.hex_e7.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaN
import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (col row : Fin n → ℂ) (e : ℂ) (i j : Fin n) :
    blk P col row e i.castSucc j.castSucc = P i j := by simp [blk]
end PI.UnitaryGroupMassFormula.HwConjInf
