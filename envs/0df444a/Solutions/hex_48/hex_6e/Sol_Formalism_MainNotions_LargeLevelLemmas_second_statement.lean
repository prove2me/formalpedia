-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.second_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:28.883155+00:00
-- url     : https://prove2.me/submissions/a7f965bd-76c8-47fc-8641-d4298723024b

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_cc.hex_c4.Thm_Formalism_MainNotions_LargeLevelLemmas_second_proposition_every_localisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
namespace Formalism.MainNotions.LargeLevelLemmas
theorem _root_.solution (D : D7) : HodgeTateFromSandwich D := by
  show ∀ i, Conclusion2 i
  exact fun i => second_proposition_every_localisation i
end Formalism.MainNotions.LargeLevelLemmas
