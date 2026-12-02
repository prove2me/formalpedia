-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.capelli_commutation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:04:39.790455+00:00
-- url     : https://prove2.me/submissions/614fe234-123e-408e-b6bb-3e65f8d8af3d

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_57.hex_bb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmBorderES
import Definitions.hex_03.hex_43.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmBorderFull
import Definitions.hex_b8.hex_f1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmMove
import Definitions.hex_fd.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmSandwich
import Definitions.hex_17.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnLevBasics
import Definitions.hex_d0.hex_ee.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnGlevImage
import Definitions.hex_d7.hex_e4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnLevTransfer
import Definitions.hex_1e.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnRuleLeft
import Definitions.hex_da.hex_6e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnRuleTorus
import Definitions.hex_a1.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnTInv
import Definitions.hex_bb.hex_da.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnTPres
import Definitions.hex_69.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmCapComm
import Definitions.hex_69.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnHermHaar
import Definitions.hex_a4.hex_34.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnWCell
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Theorems.hex_ef.hex_f8.Thm_qmCapComm_of
import Theorems.hex_2e.hex_71.Thm_Formalism_FourierDecayAlt_P_generator_gl_level
import Theorems.hex_e1.hex_f7.Thm_Formalism_FourierDecayAlt_P_generator_action_preserved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem solution : Formalism.FourierDecayAlt.Q.CapCommute := by
  first
  | exact (qmCapComm_of Formalism.FourierDecayAlt.P.generator_action_preserved Formalism.FourierDecayAlt.P.generator_gl_level)
  | (intros; exact (qmCapComm_of Formalism.FourierDecayAlt.P.generator_action_preserved Formalism.FourierDecayAlt.P.generator_gl_level))
  | (apply Formalism.FourierDecayAlt.P.generator_action_preserved <;> first | assumption | infer_instance)
