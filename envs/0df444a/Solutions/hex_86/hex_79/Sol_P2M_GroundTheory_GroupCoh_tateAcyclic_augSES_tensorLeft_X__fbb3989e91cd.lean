-- Prove2me | solution 1 for P2M_GroundTheory_GroupCoh_tateAcyclic_augSES_tensorLeft_X__fbb3989e91cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T04:09:46.289709+00:00
-- url     : https://prove2.me/submissions/3e6eb888-0e4a-4e9f-8c2c-3b9d4db767e0

import Mathlib
import Definitions.hex_74.hex_a5.Def_GroundTheory_TateCohomology_InducedNorm
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_ab.hex_b8.Def_GroundTheory_TateCohomology_TateConnecting
import Definitions.hex_44.hex_56.Def_GroundTheory_TateCohomology_AugmentationSES
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso
import Theorems.hex_4e.hex_d7.Thm_GroundTheory_GroupCoh_tateAcyclic_leftRegular_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (k G)
variable {k G}
variable (k G)
variable {k G}
variable [Fintype G]
namespace GroundTheory.GroupCoh
theorem _root_.solution (A B : Rep.{u} k G) :
    TateAcyclic (((augSES k G).obj B).map (tensorLeft A)).X₂ :=
  (tateAcyclic_leftRegular_tensor (A ⊗ B)).of_iso
    ((α_ A (Rep.leftRegular k G) B).symm ≪≫ whiskerRightIso (β_ A (Rep.leftRegular k G)) B ≪≫
      α_ (Rep.leftRegular k G) A B)
end GroundTheory.GroupCoh
