-- Prove2me | solution 1 for Formalism.MainNotions.N.bloch_kato_annihilator_above_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:34:58.971208+00:00
-- url     : https://prove2.me/submissions/537abca2-7679-45c2-aa92-4b7ea5842589

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_24.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BlochKatoAnnihilatorAboveL
import Theorems.hex_b3.hex_45.Thm_Formalism_MainNotions_LargeLevelLemmas_bkAAt_of_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (i : D.nd.Loc) (h55 : Formalism.MainNotions.LocalSituation.Conclusion5 D) (hO : LitGoodO) :
    Formalism.MainNotions.LargeLevelLemmas.BlochKatoAnnihilators (D := D) i := by
  intro w hw C _
  exact Formalism.MainNotions.LargeLevelLemmas.bkAAt_of_core (h := (h55 _ _).1) (hO := hO _ C.LL)
end Formalism.MainNotions.N
