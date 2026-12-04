-- Prove2me | solution 1 for GroundTheory.ProfCoh.d_supExtend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:12:03.954817+00:00
-- url     : https://prove2.me/submissions/ef48a994-932c-483d-915d-894aa6e3466b

import Mathlib
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Theorems.hex_30.hex_6a.Thm_GroundTheory_ProfCoh_inv_mul_mem_trans
import Theorems.hex_0b.hex_a1.Thm_GroundTheory_ProfCoh_inv_mul_mem_symm
import Theorems.hex_9f.hex_47.Thm_GroundTheory_ProfCoh_inv_mul_mem_contractNth
import Theorems.hex_62.hex_f5.Thm_GroundTheory_ProfCoh_supSection_spec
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
variable {G : Type u} [Group G] {H V : Subgroup G} [hVn : V.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution {k : Type u} [CommRing k] (M : Rep.{u} k G) {n : ℕ} {c : (Fin n → H) → M}
    (hc : ConstOnCosets V c) (hfix : ∀ v ∈ V, ∀ x, M.ρ v (c x) = c x) :
    (inhomogeneousCochains.d (Rep.res (H ⊔ V).subtype M) n).hom (supExtend V c) =
      supExtend V ((inhomogeneousCochains.d (Rep.res H.subtype M) n).hom c) := by
  funext x
  simp only [inhomogeneousCochains.d_hom_apply, supExtend]
  congr 1
  · change M.ρ (x 0 : G) _ = M.ρ (supSection H V (x 0) : G) _
    rw [show ((x 0 : G)) = (supSection H V (x 0) : G) * ((supSection H V (x 0) : G)⁻¹ * x 0) by
      group, map_mul, Module.End.mul_apply, hfix _ (supSection_spec H V (x 0))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    apply hc
    intro i
    refine inv_mul_mem_trans (supSection_spec H V _) ?_
    have e1 := congrFun (Fin.comp_contractNth (· * ·) (· * ·) (f := Subtype.val)
      (fun _ _ => rfl) j x) i
    have e2 := congrFun (Fin.comp_contractNth (· * ·) (· * ·) (f := Subtype.val)
      (fun _ _ => rfl) j fun i => supSection H V (x i)) i
    simp only [Function.comp_apply] at e1 e2
    rw [e1, e2]
    exact inv_mul_mem_contractNth j (fun i => inv_mul_mem_symm (supSection_spec H V (x i))) i
end GroundTheory.ProfCoh
