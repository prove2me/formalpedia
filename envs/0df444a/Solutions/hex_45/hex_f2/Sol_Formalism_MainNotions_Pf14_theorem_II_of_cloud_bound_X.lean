-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.theorem_II_of_cloud_bound_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:03:17.454428+00:00
-- url     : https://prove2.me/submissions/b5b4ee57-f4bc-45ab-bf12-fd0dab0193cc

import Definitions.hex_9f.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_TheoremIIOfEdgeBoundConstants
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
import Definitions.hex_e7.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GoodRankOfPrim
import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_87.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_InitialLevelMonoWeights
import Definitions.hex_9a.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SymbolRealisableIffGeneralRank
import Definitions.hex_c9.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SourcePrimitiveIntegrality
import Definitions.hex_d9.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges
import Theorems.hex_a0.hex_16.Thm_Formalism_MainNotions_Pf14_theorem_II_of_cloud_bound
import Theorems.hex_85.hex_da.Thm_Formalism_MainNotions_Pf14_restCloud_of_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (hA : tableLineDegreeFive.admitted D CLa Ck Crk Cdeg) (h14a : SourceCleaning.aux₃ D CLa' CD Csz) (h14b : PlaneGramData.aux₃ D CH CE C6 C18)
    (hRC : RestCloudX D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) : tableLineDegreeFive.ConclusionE D :=
  theorem_II_of_cloud_bound D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 hA h14a h14b
    (restCloud_of_X D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 hRC)
end Formalism.MainNotions.Pf14
