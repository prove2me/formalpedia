-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.good_path_weight_of_top_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:30:10.380558+00:00
-- url     : https://prove2.me/submissions/6e0f7da5-5cb0-40c2-8934-3c0c9a80424b

import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Definitions.hex_48.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdFromSelfEqOne
import Definitions.hex_77.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypOfTypical
import Definitions.hex_67.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfTopCount
import Theorems.hex_12.hex_80.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lemT_of_adm
import Theorems.hex_25.hex_ea.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_letter_dictionary_bounds
import Theorems.hex_1e.hex_b7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_path_weight_eq_rank
import Theorems.hex_79.hex_2c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_good_path_weight_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf.T
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) (h41 : TopCountLowerBounds 1088) : GoodPathWeight 1088 :=
  good_path_weight_of_parts 1088 (path_weight_eq_rank D hAdm.2.2.1 hAdm.2.2.2.1 hAdm.2.2.2.2.1) (lemT_of_adm D hAdm) (TE.letter_dictionary_bounds h41)
end Formalism.MainNotions.SelectionLemmas.Pf
