-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.lemma_one_eight_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:23:52.738743+00:00
-- url     : https://prove2.me/submissions/f384ed56-6fdd-448a-a9ae-fa945680801a

import Mathlib
import Definitions.hex_48.hex_61.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfDifferent
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_a9.hex_70.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightHolds
import Theorems.hex_94.hex_6a.Thm_Formalism_MainNotions_UnusedSlot33_diffK_holds
import Theorems.hex_4a.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_normK_holds
import Theorems.hex_7d.hex_95.Thm_Formalism_MainNotions_UnusedSlot33_HK_diffK_holds
import Theorems.hex_53.hex_89.Thm_Formalism_MainNotions_UnusedSlot33_HK_normK_holds
import Theorems.hex_9a.hex_67.Thm_Formalism_MainNotions_UnusedSlot33_lemma_one_eight_of_different


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) : Conclusion8 D := lemma_one_eight_of_different D (diffK_holds D) (normK_holds D)
end Formalism.MainNotions.UnusedSlot33
