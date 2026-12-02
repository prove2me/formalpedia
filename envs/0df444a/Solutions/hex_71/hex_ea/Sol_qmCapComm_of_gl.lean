-- Prove2me | solution 1 for qmCapComm_of_gl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T09:31:02.64515+00:00
-- url     : https://prove2.me/submissions/4a5f3398-27ca-4f5e-b5b4-f3a4462b1303

import Definitions.hex_9a.hex_81.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabGl
import Definitions.hex_a5.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabPres
import Definitions.hex_9f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_Transfer
import Definitions.hex_28.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_CapelliOperatorCongruence
import Definitions.hex_ec.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_QuantumDeterminantCommutes
import Definitions.hex_69.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmCapComm
import Theorems.hex_ef.hex_f8.Thm_qmCapComm_of
import Theorems.hex_e1.hex_f7.Thm_Formalism_FourierDecayAlt_P_generator_action_preserved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem solution : Formalism.FourierDecayAlt.Q.EabGlLev → Formalism.FourierDecayAlt.Q.CapCommute := by
  first
  | exact (fun hh1 => (qmCapComm_of Formalism.FourierDecayAlt.P.generator_action_preserved hh1))
  | (intros; exact (fun hh1 => (qmCapComm_of Formalism.FourierDecayAlt.P.generator_action_preserved hh1)))
  | (apply Formalism.FourierDecayAlt.P.generator_action_preserved <;> first | assumption | infer_instance)
