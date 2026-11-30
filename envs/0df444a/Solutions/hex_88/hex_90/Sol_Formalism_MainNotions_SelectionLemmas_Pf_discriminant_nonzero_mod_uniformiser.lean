-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.discriminant_nonzero_mod_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:10:07.965799+00:00
-- url     : https://prove2.me/submissions/2985b208-f1d0-4804-a02d-8f818b380f8a

import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
import Definitions.hex_ff.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_WordOrderBoundOfNumericBound
import Definitions.hex_5e.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LateVectorsDistinctTops
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
import Theorems.hex_4a.hex_63.Thm_Formalism_MainNotions_SelectionLemmas_Pf_discriminant_nonzero_of_injective_tops
import Theorems.hex_31.hex_c9.Thm_Formalism_MainNotions_SelectionLemmas_Pf_late_vectors_distinct_tops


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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution : DiscriminantNonzeroModUniformiser := discriminant_nonzero_of_injective_tops late_vectors_distinct_tops
end Formalism.MainNotions.SelectionLemmas.Pf
