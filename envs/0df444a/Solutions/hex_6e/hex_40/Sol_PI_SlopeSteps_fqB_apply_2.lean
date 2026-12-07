-- Prove2me | solution 2 for PI.SlopeSteps.fqB_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:29.979684+00:00
-- url     : https://prove2.me/submissions/b40984a7-5888-478b-871a-0bc9f3c43573

import Definitions.hex_04.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_NablaBasis
import Definitions.hex_9f.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_GramMatrixDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SlopeSteps
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.L2.DIV
variable {σ : Type}
theorem solution (c : ℚ) (P Q : MvPolynomial σ ℚ) : fqB c P Q = fockQ P Q / c := by 
  rfl
