-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.theorem_II_of_cloud_bound_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:16:17.559197+00:00
-- url     : https://prove2.me/submissions/40ddf6a1-100b-444e-82e6-e393fe809702

import Definitions.hex_9f.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_TheoremIIOfEdgeBoundConstants
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
import Definitions.hex_e7.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GoodRankOfPrim
import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_87.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_InitialLevelMonoWeights
import Definitions.hex_9a.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SymbolRealisableIffGeneralRank
import Definitions.hex_c9.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SourcePrimitiveIntegrality
import Definitions.hex_d9.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges
import Theorems.hex_45.hex_f2.Thm_Formalism_MainNotions_Pf14_theorem_II_of_cloud_bound_X
import Theorems.hex_fb.hex_97.Thm_Formalism_MainNotions_Pf14_restCloudX_of_Y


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
    (hRC : RestCloudY D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) : tableLineDegreeFive.ConclusionE D :=
  theorem_II_of_cloud_bound_X D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 hA h14a h14b
    (restCloudX_of_Y D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 hRC)
end Formalism.MainNotions.Pf14
