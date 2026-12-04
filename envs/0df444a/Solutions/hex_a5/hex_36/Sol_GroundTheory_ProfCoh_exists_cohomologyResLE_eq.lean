-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_cohomologyResLE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:23:32.802195+00:00
-- url     : https://prove2.me/submissions/0efc2d2c-b768-4c9e-944c-ef24fc76dba3

import Mathlib
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Theorems.hex_75.hex_c1.Thm_GroundTheory_ProfCoh_supExtend_inclusion
import Theorems.hex_72.hex_9b.Thm_GroundTheory_ProfCoh_isLocallyConstant_supExtend
import Theorems.hex_65.hex_30.Thm_GroundTheory_ProfCoh_d_supExtend
import Theorems.hex_7e.hex_1e.Thm_GroundTheory_ProfCoh_exists_openNormalSubgroup_constOnCosets
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_9e.hex_0b.Thm_GroundTheory_ProfCoh_Supernatural_exp_ofNat
import Theorems.hex_21.hex_5c.Thm_GroundTheory_ProfCoh_Supernatural_ofNat_one
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.Supernatural.exp_ofNat
attribute [local simp] GroundTheory.ProfCoh.Supernatural.ofNat_one
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Topology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (M : Rep.{u} k G) [IsDiscreteRep M]
namespace GroundTheory.ProfCoh
theorem _root_.solution {H : Subgroup G} (hH : IsClosed (H : Set G)) (q : ℕ)
    (x : cohomology (Rep.res H.subtype M) q) :
    ∃ (U : Subgroup G) (_ : IsOpen (U : Set G)) (hHU : H ≤ U)
      (y : cohomology (Rep.res U.subtype M) q), (cohomologyResLE M hHU q).hom y = x := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((cochainsComplex (Rep.res H.subtype M)).homologyπ q)).1 inferInstance x
  let f : locallyConstantCochains (Rep.res H.subtype M) q :=
    ((cochainsComplex (Rep.res H.subtype M)).iCycles q).hom z
  have hflc : IsLocallyConstant f.1 := f.2
  have hdf : (inhomogeneousCochains.d (Rep.res H.subtype M) q).hom f.1 = 0 := by
    have := iCycles_d_apply (cochainsComplex (Rep.res H.subtype M)) q (q + 1) z
    rw [cochainsComplex_d] at this
    exact congrArg Subtype.val this
  obtain ⟨V, hVc, hVfix⟩ := exists_openNormalSubgroup_constOnCosets M hH hflc
  set U := H ⊔ (V : Subgroup G) with hUdef
  have hUo : IsOpen (U : Set G) := Subgroup.isOpen_mono le_sup_right V.isOpen'
  let F : locallyConstantCochains (Rep.res U.subtype M) q :=
    ⟨supExtend (V : Subgroup G) f.1, isLocallyConstant_supExtend V.isOpen' hVc⟩
  have hF : ((cochainsComplex (Rep.res U.subtype M)).d q
      ((ComplexShape.up ℕ).next q)).hom F = 0 := by
    rw [show (ComplexShape.up ℕ).next q = q + 1 by simp, cochainsComplex_d]
    apply Subtype.ext
    change (inhomogeneousCochains.d (Rep.res U.subtype M) q).hom
      (supExtend (H := H) (V : Subgroup G) f.1) = 0
    rw [d_supExtend M hVc hVfix, hdf]
    rfl
  obtain ⟨zF, hzF⟩ := exists_iCycles_eq (cochainsComplex (Rep.res U.subtype M)) F hF
  refine ⟨U, hUo, le_sup_left, ((cochainsComplex _).homologyπ q).hom zF, ?_⟩
  change (HomologicalComplex.homologyMap (cochainsMapAlong (Subgroup.inclusion (le_sup_left : H ≤ U))
    (continuous_subgroup_inclusion _) (resResHom M _)) q).hom
      (((cochainsComplex _).homologyπ q).hom zF) = _
  rw [homologyMap_homologyπ_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective ((cochainsComplex (Rep.res H.subtype M)).iCycles q)).1
    inferInstance
  rw [iCycles_cyclesMap_apply, hzF]
  apply Subtype.ext
  funext h
  exact supExtend_inclusion hVc h
end GroundTheory.ProfCoh
