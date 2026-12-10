-- Prove2me | solution 1 for GlobalTheory.T.polynomial_transition_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:18:30.578776+00:00
-- url     : https://prove2.me/submissions/cada036c-719f-4d39-89a4-f2bcb14aae82

import Mathlib
import Definitions.hex_4b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialTransitionOfMap
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_34.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialTransitionOfMapStatement
import Theorems.hex_72.hex_f0.Thm_GlobalTheory_TorRef_polTransSt_of_polMapSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PolMapSt → PolTransSt := by
  first | exact @GlobalTheory.TorRef.polTransSt_of_polMapSt | exact GlobalTheory.TorRef.polTransSt_of_polMapSt | (intros; apply GlobalTheory.TorRef.polTransSt_of_polMapSt <;> assumption)
end _root_.GlobalTheory.T
