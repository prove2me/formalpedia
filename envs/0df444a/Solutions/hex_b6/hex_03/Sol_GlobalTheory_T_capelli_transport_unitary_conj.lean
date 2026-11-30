-- Prove2me | solution 1 for GlobalTheory.T.capelli_transport_unitary_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:31:14.93344+00:00
-- url     : https://prove2.me/submissions/21fa7a6c-7565-4531-a3b3-94d2312bf04c

import Mathlib
import Definitions.hex_82.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliTransportUnitaryConj
import Definitions.hex_a3.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_Smooth
import Definitions.hex_ee.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliTransportUnitaryConjStatement
import Theorems.hex_52.hex_0b.Thm_GlobalTheory_capelli_transport_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PI.UnitaryGroupMassFormula.CapelliEig.CapTransport := by
  first | exact @GlobalTheory.capelli_transport_conj | exact GlobalTheory.capelli_transport_conj | (intros; apply GlobalTheory.capelli_transport_conj <;> assumption)
end _root_.GlobalTheory.T
