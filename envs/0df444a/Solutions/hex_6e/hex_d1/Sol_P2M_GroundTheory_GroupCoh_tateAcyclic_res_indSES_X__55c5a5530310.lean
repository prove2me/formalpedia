-- Prove2me | solution 1 for P2M_GroundTheory_GroupCoh_tateAcyclic_res_indSES_X__55c5a5530310
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T07:05:41.081575+00:00
-- url     : https://prove2.me/submissions/3ad7f886-ee70-42e7-823e-e757a6c056d1

import Mathlib
import Definitions.hex_7c.hex_c6.Def_GroundTheory_TateCohomology_CohTrivialBasic
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_d0.hex_14.Def_GroundTheory_TateCohomology_TateUnique
import Theorems.hex_8d.hex_32.Thm_GroundTheory_GroupCoh_cohTrivial_ind_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
namespace GroundTheory.GroupCoh
theorem _root_.solution (U : Subgroup G) [Fintype U] (A : Rep.{u} k G) :
    TateAcyclic ((resFunctor U.subtype).obj (indSES.obj A).X₂) :=
  cohTrivial_ind_bot _ U
end GroundTheory.GroupCoh
