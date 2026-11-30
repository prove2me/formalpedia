-- Prove2me | solution 1 for Formalism.MainNotions.product_zeroth_first_parts.closed_statement_of_all_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:20.860806+00:00
-- url     : https://prove2.me/submissions/2fde1f65-549f-48fa-a3e1-59278a728460

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Theorems.hex_66.hex_89.Thm_Formalism_MainNotions_product_zeroth_first_parts_family_statement_of_all_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
open Formalism.BasicNotions
namespace Formalism.MainNotions.product_zeroth_first_parts
theorem _root_.solution (h : RealisationStatementAll) (hSB : MinorProdSpanHasCompl) (𝒞 : Formalism.MainNotions.FamClass) : ClosedAbsoluteShare 𝒞 := by
  obtain ⟨⟨C, hC⟩, h4⟩ := h hSB
  refine ⟨C, 1, one_pos, fun eps _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm CH _ _ => family_statement_of_all_bounds hC h4 Fm CH⟩⟩
end Formalism.MainNotions.product_zeroth_first_parts
