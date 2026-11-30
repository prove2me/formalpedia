-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyInfl_fundamentalClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:03:39.304583+00:00
-- url     : https://prove2.me/submissions/a048ce1f-e54a-4420-925b-d730c928a760

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Theorems.hex_3a.hex_04.Thm_GroundTheory_ProfCoh_mem_range_cohomologyInfl_two_iff
import Theorems.hex_47.hex_68.Thm_GroundTheory_ProfCoh_PreClassFormation_mem_range_cohomologyInfl_two_iff
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_f0.hex_39.Thm_GroundTheory_ProfCoh_PreClassFormation_resLE_eq_zero_iff
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_89.hex_b8.Thm_GroundTheory_ProfCoh_QZ_nsmul_mk_one_div
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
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
include hVU
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution (hVinj : Function.Injective (F.inv V))
    (hex : ∃ x : H2Open C U, F.inv U x = QZ.mk (1 / ((V : Subgroup G).relIndex U : ℚ))) :
    F.inv U ((cohomologyInfl (Rep.res (U : Subgroup G).subtype C)
        ((V : Subgroup G).subgroupOf U) 2).hom (F.fundamentalClass U V)) =
      QZ.mk (1 / ((V : Subgroup G).relIndex U : ℚ)) := by
  obtain ⟨x, hx⟩ := hex
  have hres : (cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom x = 0 :=
    (F.resLE_eq_zero_iff hVU hVinj x).2 (by rw [hx]; exact QZ.nsmul_mk_one_div _)
  obtain ⟨y, hy⟩ := (F.mem_range_cohomologyInfl_two_iff hVU x).2 hres
  have : Nonempty (H2Quotient C U V) := ⟨0⟩
  exact Function.invFun_eq (f := fun y : H2Quotient C U V => F.inv U ((cohomologyInfl
    (Rep.res (U : Subgroup G).subtype C) ((V : Subgroup G).subgroupOf U) 2).hom y))
    ⟨y, by simp only [hy, hx]⟩
end GroundTheory.ProfCoh.PreClassFormation
