-- Prove2me | solution 1 for capelli_det_commute
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:19:27.898438+00:00
-- url     : https://prove2.me/submissions/1413d633-c8b5-4ae5-bfea-e5ef2fe4985b

import Definitions.hex_9a.hex_81.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabGl
import Definitions.hex_a5.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabPres
import Definitions.hex_9f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_Transfer
import Definitions.hex_28.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_CapelliOperatorCongruence
import Definitions.hex_ec.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_QuantumDeterminantCommutes
import Definitions.hex_69.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmCapComm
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
