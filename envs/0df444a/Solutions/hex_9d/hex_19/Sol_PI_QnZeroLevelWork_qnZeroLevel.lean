-- Prove2me | solution 1 for PI.QnZeroLevelWork.qnZeroLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:55.872249+00:00
-- url     : https://prove2.me/submissions/9843ee96-2854-46b1-84b0-5cdbcc2f62d8

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_c8.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroLevelIndex_SecondMinorZeroLevelFormula
import Theorems.hex_fe.hex_51.Thm_PI_QnZeroLevelWork_capLZero
import Theorems.hex_9b.hex_5b.Thm_PI_QnZeroLevelWork_tLZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.QnZeroLevelWork
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
namespace PI.QnZeroLevelWork
theorem _root_.solution : CapLZero ∧ TLZero := ⟨capLZero, tLZero⟩
end PI.QnZeroLevelWork
