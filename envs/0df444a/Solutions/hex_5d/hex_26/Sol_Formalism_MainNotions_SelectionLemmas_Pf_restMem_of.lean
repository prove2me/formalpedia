-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restMem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:31:54.633358+00:00
-- url     : https://prove2.me/submissions/212ab2e8-ebc7-4662-a0e8-8cd21cce77a2

import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
import Definitions.hex_15.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
import Theorems.hex_40.hex_52.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restMemC_of
import Theorems.hex_03.hex_b8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restMemD_of
import Theorems.hex_b7.hex_5a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restMemA_of
import Theorems.hex_9b.hex_34.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restMemB_of
import Theorems.hex_17.hex_16.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restMem_of_rests


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) : RestMem 1088 :=
  restMem_of_rests 1088 (restMemA_of D hAdm 1088) (restMemB_of D hAdm 1088) (restMemC_of D hAdm)
    (restMemD_of D hAdm 1088)
end Formalism.MainNotions.SelectionLemmas.Pf
