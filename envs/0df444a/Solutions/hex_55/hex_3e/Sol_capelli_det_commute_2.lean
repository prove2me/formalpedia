-- Prove2me | solution 2 for capelli_det_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:22.271162+00:00
-- url     : https://prove2.me/submissions/9b6296d9-fc77-4927-8b0f-0d5ea2d8fcd7

import Definitions.hex_9a.hex_81.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabGl
import Definitions.hex_a5.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabPres
import Definitions.hex_9f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_Transfer
import Definitions.hex_28.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_CapelliOperatorCongruence
import Definitions.hex_ec.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_QuantumDeterminantCommutes
import Definitions.hex_69.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmCapComm
import Theorems.hex_71.hex_ea.Thm_qmCapComm_of_gl
import Theorems.hex_13.hex_65.Thm_qnEabGl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.Q.CapCommute :=
  qmCapComm_of_gl qnEabGl
