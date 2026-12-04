-- Prove2me | solution 1 for GroundTheory.ProfCoh.BaseDualityHypotheses.injective_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:03.945287+00:00
-- url     : https://prove2.me/submissions/73131c2d-5aa9-45d5-a00a-bbe3ccf15c79

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_4a.hex_15.Thm_GroundTheory_ProfCoh_cupPairing_pairingRes_zmodMulPairing_one
import Theorems.hex_14.hex_31.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_T_compactCupRes_localToCompact_zero
import Theorems.hex_3d.hex_c4.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_T_compactCupRes_localToCompact_one
import Theorems.hex_1a.hex_be.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_eq_zero_of_forall_compactCupRes_zmodMulPairing
import Theorems.hex_52.hex_d8.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_nsmul_local_cohomology_D
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_df.hex_ab.Thm_GroundTheory_ProfCoh_QZDual_addCharEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_7e.hex_b3.Thm_GroundTheory_ProfCoh_QZ_addCharEquiv_apply
import Theorems.hex_43.hex_1d.Thm_GroundTheory_ProfCoh_QZ_evalHom_apply
import Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_fc.hex_92.Thm_GroundTheory_ProfCoh_coe_mackeyOpenSubgroup
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8c.hex_51.Thm_GroundTheory_ProfCoh_compactCohomologyMap_id
import Theorems.hex_85.hex_e1.Thm_GroundTheory_ProfCoh_compactCohomology_exact_global
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_a2.hex_ba.Thm_GroundTheory_ProfCoh_mackeyProj_hom_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ea.hex_82.Thm_GroundTheory_ProfCoh_pairingHom_tmul
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_24.hex_ab.Thm_GroundTheory_ProfCoh_toCartierDualCartierDual_hom_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_24.hex_c1.Thm_GroundTheory_ProfCoh_zmodMulPairing_tmul
import Theorems.hex_c6.hex_9f.Thm_GroundTheory_ProfCoh_zmod_exists_comp_eq_of_ker_le
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
import Theorems.hex_b9.hex_c9.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.evalHom_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cartierDualZModIso_hom
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_mackeyOpenSubgroup
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.compactCohomologyMap_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mackeyProj_hom_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.pairingHom_tmul
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] GroundTheory.ProfCoh.toCartierDualCartierDual_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.zmodMulPairing_tmul
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
attribute [local simp] P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {ι : Type u} [Fintype ι] [Nonempty ι] {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] [∀ v, CompactSpace (H v)] [∀ v, TotallyDisconnectedSpace (H v)]
  {φ : ∀ v, H v →ₜ* G} {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {hD : ∀ d : D, n • d = 0} {t : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ ZMod n}
  {T : compactCohomologyRes φ D 3 →+ ZMod n}
open GroundTheory.ProfCoh.BaseDualityHypotheses
variable (hyp : BaseDualityHypotheses φ D hD t T)
include hyp
omit [CompactSpace G] [TotallyDisconnectedSpace G] [Nonempty ι]
namespace GroundTheory.ProfCoh.BaseDualityHypotheses
theorem _root_.solution (h : 2 + 1 = 3) : Function.Injective (compactZmodDualityMap φ D hD T h) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : ∀ y : compactCohomologyRes φ D 1,
      T (compactCupRes φ (zmodMulPairingRight n D hD) ((Nat.add_comm 1 2).trans h) y x) = 0 :=
    fun y => DFunLike.congr_fun hx y

  have hres : ∀ v, (cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (𝟙 _) 2).hom x = 0 := by
    intro v
    apply (hyp.loc_two v).1
    refine AddMonoidHom.ext fun η => ?_
    have e := hx' ((localToCompact φ D (fun v => Rep.res (φ v).toMonoidHom D) (fun _ => 𝟙 _) 0).hom
      (Pi.single v η))
    rw [hyp.T_compactCupRes_localToCompact_zero, Finset.sum_eq_single v (fun w _ hw => by
      rw [Pi.single_eq_of_ne hw, map_zero, LinearMap.zero_apply, map_zero]) (fun hv => absurd (Finset.mem_univ v) hv),
      Pi.single_eq_same] at e
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, bilinAddHom_apply, map_zero,
      AddMonoidHom.zero_apply]
    exact e

  obtain ⟨xc, hxc⟩ := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
    (compactCohomology_exact_global φ (zmodRep.{u} G n) _ (fun _ => 𝟙 _) 2)
    (show (globalToLocal φ (zmodRep.{u} G n) _ (fun _ => 𝟙 _) 2).hom x = 0 from funext hres)

  let lam : cohomology D 1 →+ ZMod n :=
    T.comp (bilinAddHom (compactCupRes φ (zmodMulPairing n D hD) (show 2 + 1 = 3 from rfl)) xc)
  have hker : (globalToLocal φ D (fun v => Rep.res (φ v).toMonoidHom D) (fun _ => 𝟙 _) 1).hom.toAddMonoidHom.ker ≤
      lam.ker := by
    intro y hy
    obtain ⟨yc, rfl⟩ := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
      (compactCohomology_exact_global φ D _ (fun _ => 𝟙 _) 1) hy
    rw [AddMonoidHom.mem_ker]
    change T (compactCupRes φ (zmodMulPairing n D hD) (show 2 + 1 = 3 from rfl) xc _) = 0
    rw [← hyp.swap yc xc, hxc]
    exact hx' yc
  obtain ⟨Λ, hΛ⟩ := zmod_exists_comp_eq_of_ker_le (nsmul_local_cohomology_D hD 1) _ lam hker
  choose ξ hξ using fun v => hyp.loc_one v (Λ.comp
    (AddMonoidHom.single (fun w => cohomology (Rep.res (φ w).toMonoidHom D) 1) v))

  have hw : ∀ y : cohomology D 1, T (compactCupRes φ (zmodMulPairing n D hD) (show 2 + 1 = 3 from rfl)
      (xc + (localToCompact φ (zmodRep.{u} G n) (fun v => Rep.res (φ v).toMonoidHom (zmodRep.{u} G n))
        (fun _ => 𝟙 _) 1).hom ξ) y) = 0 := by
    intro y
    rw [map_add, LinearMap.add_apply, map_add, hyp.T_compactCupRes_localToCompact_one]
    have h1 : T (compactCupRes φ (zmodMulPairing n D hD) (show 2 + 1 = 3 from rfl) xc y) =
        ∑ v, t v (cupPairing (pairingRes (φ v).toMonoidHom (zmodMulPairingRight n D hD)) (show 1 + 1 = 2 from rfl)
          ((cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (𝟙 _) 1).hom y) (ξ v)) := by
      change lam y = _
      rw [← hΛ, AddMonoidHom.comp_apply]
      conv_lhs => rw [← Finset.univ_sum_single ((globalToLocal φ D _ (fun _ => 𝟙 _) 1).hom.toAddMonoidHom y)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have := DFunLike.congr_fun (hξ v) ((cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v))
        (𝟙 _) 1).hom y)
      exact this.symm
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [cupPairing_pairingRes_zmodMulPairing_one, map_neg, add_neg_cancel]
  have hw0 := hyp.eq_zero_of_forall_compactCupRes_zmodMulPairing _ hw
  have hxc' : xc = -(localToCompact φ (zmodRep.{u} G n) (fun v => Rep.res (φ v).toMonoidHom (zmodRep.{u} G n))
      (fun _ => 𝟙 _) 1).hom ξ := eq_neg_of_add_eq_zero_left hw0
  rw [← hxc, hxc', map_neg]
  have hz := ConcreteCategory.congr_hom (localToCompact_compactToGlobal φ (zmodRep.{u} G n)
    (fun v => Rep.res (φ v).toMonoidHom (zmodRep.{u} G n)) (fun _ => 𝟙 _) 1) ξ
  rw [ConcreteCategory.comp_apply] at hz
  rw [hz, neg_eq_zero]
  rfl
end GroundTheory.ProfCoh.BaseDualityHypotheses
