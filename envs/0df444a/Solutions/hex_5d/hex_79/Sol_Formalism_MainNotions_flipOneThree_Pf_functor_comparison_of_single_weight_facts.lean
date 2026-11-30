-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.functor_comparison_of_single_weight_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:30:37.769299+00:00
-- url     : https://prove2.me/submissions/b80ca271-3cc0-40f2-99e9-1cd71b81fc74

import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_2c.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeightFacts
import Theorems.hex_fb.hex_ef.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_existsIO__a4237126e52b
import Theorems.hex_cf.hex_d1.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_existsPR__f1fbe95353e6
import Theorems.hex_d4.hex_d0.Thm_Formalism_MainNotions_flipOneThree_Pf_regroupP
import Theorems.hex_be.hex_73.Thm_Formalism_MainNotions_flipOneThree_Pf_functor_comparison_of_single_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (h : SingleWeightLatticeComparison) : LatticeFunctorComparison := functor_comparison_of_single_weight existsIO' existsPR' regroupP h
end Formalism.MainNotions.flipOneThree.Pf
