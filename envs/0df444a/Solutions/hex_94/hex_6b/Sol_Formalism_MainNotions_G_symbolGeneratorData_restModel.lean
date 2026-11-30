-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.restModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:31.570124+00:00
-- url     : https://prove2.me/submissions/5db318a3-4f37-41e2-b6e3-cd67879f3d02

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Theorems.hex_eb.hex_23.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_eL_le
import Theorems.hex_2c.hex_15.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_eL_lt
import Theorems.hex_89.hex_00.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_eL_mem
import Theorems.hex_2c.hex_bf.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_eL_surj
import Theorems.hex_f5.hex_6d.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_f_inj
import Theorems.hex_68.hex_f0.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_val_tr
import Theorems.hex_a5.hex_59.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_lam_tr
import Theorems.hex_0d.hex_a4.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_comp_gen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_63.hex_77.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_multidegree_fun
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution : RestModel := by
  intro O _ _ n' r K _ _ _ F j m th o dd xi hxi hhom
  unfold XX' at hxi
  have h1 := (Submodule.mem_inf.1 hxi).1
  have h2 : xi ∈ Submodule.map (plnm F j O K).toLinearMap (Submodule.span O (GenM (O := O) (K := K) F j m th)) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨A, G, M, hA, hG, hC, rfl⟩
    obtain ⟨A0, rfl⟩ := exists_rename_eq_of_vars_subset_range A _ (md_f_inj F j r) (by
      intro v hv
      obtain ⟨i, hi⟩ := md_eL_surj F j ((mem_supported.1 hA) hv)
      exact ⟨(i, v.2), by simp [hi]⟩)
    obtain ⟨G0, rfl⟩ := exists_rename_eq_of_vars_subset_range G _ (md_f_inj F j K) (by
      intro v hv
      obtain ⟨i, hi⟩ := md_eL_surj F j ((mem_supported.1 hG) hv).1
      exact ⟨(i, v.2), by simp [hi]⟩)
    refine ⟨rename (plVar (K := K)) A0 * rename (tanVar (r := r)) G0,
      ⟨A0, G0, fun i => M (eL F j i), ?_, ?_, ?_, rfl⟩, ?_⟩
    · intro v hv
      obtain ⟨m0, hm0, hvm⟩ := (mem_vars_iff_mem_support _).1 hv
      have h3 : (eL F j v.1, v.2) ∈ (rename (fun v : Fin (Mj F j) × Fin K => (eL F j v.1, v.2)) G0).vars := by
        refine (mem_vars_iff_mem_support _).2
          ⟨Finsupp.mapDomain (fun v : Fin (Mj F j) × Fin K => (eL F j v.1, v.2)) m0, ?_, ?_⟩
        · rw [support_rename_of_injective (md_f_inj F j K)]
          exact Finset.mem_image_of_mem _ hm0
        · rw [Finsupp.mem_support_iff]
          have := Finsupp.mapDomain_apply (md_f_inj F j K) m0 v
          rw [this]
          exact Finsupp.mem_support_iff.1 hvm
      exact ((mem_supported.1 hG) h3).2
    · intro i hi
      have hc := hC (eL F j i) (md_eL_mem F j i) hi
      rw [md_lam_tr F j {y | y ≤ eL F j i} {y | y ≤ i} (fun i' => md_eL_le F j i' i),
        md_lam_tr F j {y | y < eL F j i} {y | y < i} (fun i' => md_eL_lt F j i' i),
        md_val_tr F j {y | y ≤ eL F j i} {y | y ≤ i} (fun i' => md_eL_le F j i' i),
        md_val_tr F j {y | y < eL F j i} {y | y < i} (fun i' => md_eL_lt F j i' i)] at hc
      exact ⟨hc.1, hc.2.1⟩
    · intro i hi
      have hc := (hC (eL F j i) (md_eL_mem F j i) hi).2.2
      rw [md_val_tr F j {y | y < eL F j i} {y | y < i} (fun i' => md_eL_lt F j i' i)] at hc
      exact hc
    · show plnm F j O K _ = _
      unfold plnm plEmb nmEmb
      rw [map_mul, rename_rename, rename_rename, rename_rename, rename_rename]
      rfl
  obtain ⟨ξ0, hξ0, rfl⟩ := h2
  have hwh : IsWeightedHomogeneous letterWeight ξ0 (fun i => dd (eL F j i)) := by
    intro m0 hm0
    rw [weight_eq_multidegree_fun]
    funext i
    rw [mem_restrictSupport_iff] at hhom
    have h3 : Finsupp.mapDomain (fun v : Fin (Mj F j) × Fin (r + K) => (eL F j v.1, v.2)) m0 ∈
        ((plnm F j O K).toLinearMap ξ0).support := by
      show _ ∈ (rename _ ξ0).support
      rw [support_rename_of_injective (md_f_inj F j (r + K))]
      exact Finset.mem_image_of_mem _ (mem_support_iff.2 hm0)
    have h4 := hhom (Finset.mem_coe.2 h3) (eL F j i) (md_eL_mem F j i)
    rw [← h4]
    unfold multideg
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (Finsupp.mapDomain_apply (md_f_inj F j (r + K)) m0 (i, c)).symm
  have h5 := md_comp_gen F j m th (fun i => dd (eL F j i)) hξ0
  rw [hwh.weightedHomogeneousComponent_same] at h5
  have h6 := Submodule.mem_map_of_mem (f := (plnm F j O K).toLinearMap) h5
  rw [Submodule.map_span] at h6
  refine Submodule.span_mono ?_ h6
  rintro _ ⟨P0, ⟨d', d'', A, G, Mx, a1, a2, a3, a4, a5, a6, rfl⟩, rfl⟩
  exact ⟨d', d'', A, G, Mx, a1, a2, a3, a4, a5, a6, rfl⟩
end Formalism.MainNotions.G.symbolGeneratorData
