-- Prove2me | solution 3 for PI.SlopeSteps.fqB_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:57.335025+00:00
-- url     : https://prove2.me/submissions/647f87d3-cdb6-498a-96d8-625cea3074ea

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold fqB; try unfold fockQ; first | rfl | simp_all | ring | omega | grind | aesop)
