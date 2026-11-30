-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lemmaSMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:12:41.820423+00:00
-- url     : https://prove2.me/submissions/17883324-d4f4-448b-a05c-843701dbb5b4

import Definitions.hex_9b.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudCount
import Definitions.hex_93.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LemmaSMat
import Definitions.hex_e9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsRetractionBasis
import Theorems.hex_40.hex_78.Thm_Formalism_MainNotions_flipOneThree_Pf_KP_lemmaSMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : LemmaSMat := fun O _ _ _ σ ρ z1 z2 h1 h2 N B => KP.lemmaSMat σ ρ z1 z2 h1 h2 N B
end Formalism.MainNotions.flipOneThree.Pf
