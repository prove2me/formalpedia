-- Prove2me | solution 1 for GlobalTheory.T.smallPair_pairing_at_one_gluedPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:00:07.92278+00:00
-- url     : https://prove2.me/submissions/02eb28d4-39be-45d8-8a0b-dec980e16910

import Mathlib
import Definitions.hex_8c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallPairPairingAtOneGluedPlace
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_68.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallPairPairingAtOneGluedPlaceStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_63.hex_6d.Thm_GlobalTheory_FinPl_smallOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.SmallOne D := by
  first | exact @GlobalTheory.FinPl.smallOne | exact GlobalTheory.FinPl.smallOne | (intros; apply GlobalTheory.FinPl.smallOne <;> assumption)
end _root_.GlobalTheory.T
