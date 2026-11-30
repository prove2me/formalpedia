-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyInflQuot_cohomologyRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:17:56.337019+00:00
-- url     : https://prove2.me/submissions/12082bce-647d-4fc2-889e-2023d8abbefa

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_5b.hex_f5.Thm_GroundTheory_ProfCoh_cohomologyRes_comp_cohomologyInflQuot
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
variable (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U))
omit [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution (z : H2Quotient C U V) :
    F.inv (quotPreimageOpen hVU S) ((cohomologyInflQuot C S 2).hom
        ((cohomologyRes ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants
          ((V : Subgroup G).subgroupOf U)) S 2).hom z)) =
      ((quotPreimageOpen hVU S : Subgroup G).relIndex U) •
        F.inv U ((cohomologyInfl (Rep.res (U : Subgroup G).subtype C)
          ((V : Subgroup G).subgroupOf U) 2).hom z) := by
  have h := congrArg (fun φ => φ.hom z) (cohomologyRes_comp_cohomologyInflQuot C S 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h]
  exact F.inv_res U (quotPreimageOpen hVU S) (quotPreimage_le S) _
end GroundTheory.ProfCoh.PreClassFormation
