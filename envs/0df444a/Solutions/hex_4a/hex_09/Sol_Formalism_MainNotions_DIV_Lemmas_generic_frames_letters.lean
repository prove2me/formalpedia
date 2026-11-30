-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Lemmas.generic_frames_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:50.429386+00:00
-- url     : https://prove2.me/submissions/43b88659-a6b6-4791-b4c1-55deacc2539b

import Definitions.hex_8a.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_WeightFramesOfSubgroupFrames
import Definitions.hex_81.hex_2c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GenFrameSB
import Definitions.hex_12.hex_42.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GenericFramesLetters
import Theorems.hex_d1.hex_61.Thm_Formalism_MainNotions_DIV_Lemmas_cutKW_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Lemmas
namespace Formalism.MainNotions.DIV.Lemmas
theorem _root_.solution : Formalism.MainNotions.product_zeroth_first_parts.Conclusion4 := by
  intro l _ d _ N0 N1 nu Th B
  apply cutKW_holds
end Formalism.MainNotions.DIV.Lemmas
