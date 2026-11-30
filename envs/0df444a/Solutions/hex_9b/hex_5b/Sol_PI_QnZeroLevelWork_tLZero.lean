-- Prove2me | solution 1 for PI.QnZeroLevelWork.tLZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:25.206464+00:00
-- url     : https://prove2.me/submissions/e289297c-94f0-44e4-99ef-47f28962f21e

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_c8.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroLevelIndex_SecondMinorZeroLevelFormula
import Theorems.hex_c3.hex_13.Thm_PI_QnZeroLevelWork_chat_eq
import Theorems.hex_1b.hex_a2.Thm_PI_QnZeroLevelWork_second_minor_zero_level
import Theorems.hex_b1.hex_63.Thm_PI_QnZeroLevelWork_uC_eq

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
theorem _root_.solution : TLZero := by
  intro E _ _ k r z z' Y p q f
  have hu := uC_eq k r Y
  fin_cases p <;> fin_cases q
  · show capL (k + 1) r 0 (uC (k + 1) r 0 Y) f = _
    rw [hu]
    rfl
  · show -(chatL (EH (k + 1) r) (posL (k + 1) r 0) (uC (k + 1) r 0 Y - 1) (fun _ => xv (k + 1) r z' 0)
      (ybv (k + 1) r z 0) f) = _
    rw [hu, chat_eq]
    rfl
  · show -(chatL (EH (k + 1) r) (posL (k + 1) r 0) (uC (k + 1) r 0 Y) (yv (k + 1) r z 0)
      (fun _ => xbv (k + 1) r z' 0) f) = _
    rw [hu, chat_eq]
    rfl
  · show -(chat2L (EH (k + 1) r) (posL (k + 1) r 0) (uC (k + 1) r 0 Y - 1) (yv (k + 1) r z 0)
      (fun _ => xv (k + 1) r z' 0) (ybv (k + 1) r z 0) (fun _ => xbv (k + 1) r z' 0) f) = _
    rw [hu, second_minor_zero_level]
    rfl
end PI.QnZeroLevelWork
