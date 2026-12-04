-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_cohomologyRes_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:24:05.731298+00:00
-- url     : https://prove2.me/submissions/0ace681c-e6db-460a-858d-ce943d268e29

import Mathlib
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Theorems.hex_0b.hex_a1.Thm_GroundTheory_ProfCoh_inv_mul_mem_symm
import Theorems.hex_62.hex_f5.Thm_GroundTheory_ProfCoh_supSection_spec
import Theorems.hex_72.hex_9b.Thm_GroundTheory_ProfCoh_isLocallyConstant_supExtend
import Theorems.hex_65.hex_30.Thm_GroundTheory_ProfCoh_d_supExtend
import Theorems.hex_a9.hex_59.Thm_GroundTheory_ProfCoh_constOnCosets_mono
import Theorems.hex_7e.hex_1e.Thm_GroundTheory_ProfCoh_exists_openNormalSubgroup_constOnCosets
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_9e.hex_0b.Thm_GroundTheory_ProfCoh_Supernatural_exp_ofNat
import Theorems.hex_21.hex_5c.Thm_GroundTheory_ProfCoh_Supernatural_ofNat_one
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_ca.hex_fc.Thm_GroundTheory_ProfCoh_exists_openNormalSubgroup_fin_of_isLocallyConstant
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
    (x : cohomology M (q + 1)) (hx : (cohomologyRes M H (q + 1)).hom x = 0) :
    ∃ (U : Subgroup G) (_ : IsOpen (U : Set G)) (_ : H ≤ U),
      (cohomologyRes M U (q + 1)).hom x = 0 := by
  obtain ⟨z, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((cochainsComplex M).homologyπ (q + 1))).1 inferInstance x
  let f : locallyConstantCochains M (q + 1) := ((cochainsComplex M).iCycles (q + 1)).hom z
  have hx' : ((cochainsComplex (Rep.res H.subtype M)).homologyπ (q + 1)).hom
      ((HomologicalComplex.cyclesMap (cochainsMapAlong H.subtype (continuous_subgroup_subtype H)
        (𝟙 _)) (q + 1)).hom z) = 0 := by
    rw [← homologyMap_homologyπ_apply]
    exact hx
  obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff _ _).1 hx'
  rw [iCycles_cyclesMap_apply] at hw
  generalize hj : (ComplexShape.up ℕ).prev (q + 1) = j at w hw
  have hjq : j = q := by
    rw [← hj]
    simp
  subst hjq
  have hwlc : IsLocallyConstant (w : locallyConstantCochains (Rep.res H.subtype M) j).1 := w.2
  obtain ⟨V₁, hV₁c, hV₁fix⟩ := exists_openNormalSubgroup_constOnCosets M hH hwlc
  obtain ⟨V₂, hV₂⟩ := exists_openNormalSubgroup_fin_of_isLocallyConstant f.2
  obtain ⟨V, hV⟩ := OpenNormalSubgroup.exists_le_of_finite (fun b : Bool => if b then V₁ else V₂)
  set c := (w : locallyConstantCochains (Rep.res H.subtype M) j).1 with hcdef
  have hVc : ConstOnCosets (V : Subgroup G) c := constOnCosets_mono (hV true) hV₁c
  have hVfix : ∀ v ∈ (V : Subgroup G), ∀ x, M.ρ v (c x) = c x :=
    fun v hv => hV₁fix v (hV true hv)
  set U := H ⊔ (V : Subgroup G) with hUdef
  let w' : locallyConstantCochains (Rep.res U.subtype M) j :=
    ⟨supExtend (V : Subgroup G) c, isLocallyConstant_supExtend V.isOpen' hVc⟩
  refine ⟨U, Subgroup.isOpen_mono le_sup_right V.isOpen', le_sup_left, ?_⟩
  change (HomologicalComplex.homologyMap (cochainsMapAlong U.subtype (continuous_subgroup_subtype U)
    (𝟙 _)) (j + 1)).hom (((cochainsComplex M).homologyπ (j + 1)).hom z) = 0
  rw [homologyMap_homologyπ_apply]
  have hcyc : (HomologicalComplex.cyclesMap (cochainsMapAlong U.subtype
      (continuous_subgroup_subtype U) (𝟙 _)) (j + 1)).hom z =
      ((cochainsComplex _).toCycles j (j + 1)).hom w' := by
    apply (ModuleCat.mono_iff_injective ((cochainsComplex _).iCycles (j + 1))).1 inferInstance
    rw [iCycles_cyclesMap_apply]
    rw [show ((cochainsComplex (Rep.res U.subtype M)).iCycles (j + 1)).hom
      (((cochainsComplex _).toCycles j (j + 1)).hom w') =
        ((cochainsComplex _).d j (j + 1)).hom w' from
      congrArg (fun φ => ModuleCat.Hom.hom φ w') ((cochainsComplex _).toCycles_i j (j + 1))]
    rw [cochainsComplex_d]
    apply Subtype.ext
    change _ = (inhomogeneousCochains.d (Rep.res U.subtype M) j).hom
      (supExtend (H := H) (V : Subgroup G) c)
    rw [d_supExtend M hVc hVfix]
    have hw' : (inhomogeneousCochains.d (Rep.res H.subtype M) j).hom c =
        fun h => f.1 fun i => (h i : G) := by
      rw [cochainsComplex_d] at hw
      exact congrArg Subtype.val hw
    rw [hw']
    funext u
    change f.1 (fun i => (u i : G)) = f.1 fun i => (supSection H (V : Subgroup G) (u i) : G)
    exact hV₂ _ _ fun i => hV false (inv_mul_mem_symm (supSection_spec H (V : Subgroup G) (u i)))
  rw [hcyc]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ w')
    ((cochainsComplex _).toCycles_comp_homologyπ j (j + 1))
end GroundTheory.ProfCoh
