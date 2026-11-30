-- Prove2me | solution 1 for GlobalTheory.LoopC.WMem.iXY_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:07:11.955548+00:00
-- url     : https://prove2.me/submissions/c19027db-141f-426c-a8d8-60fc8d9437c2

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_98.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsExtra
import Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectors
import Theorems.hex_c3.hex_59.Thm_GlobalTheory_LoopC_WMem_mem_orth
import Theorems.hex_dd.hex_5e.Thm_GlobalTheory_LoopC_WMem_hT_symm
import Theorems.hex_e0.hex_6f.Thm_GlobalTheory_LoopC_WMem_hT_zero
import Theorems.hex_c6.hex_78.Thm_GlobalTheory_LoopC_WMem_hT_span
import Theorems.hex_7e.hex_03.Thm_GlobalTheory_LoopC_WMem_eq_zero_of_dual
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.WMem
namespace GlobalTheory.LoopC.WMem
theorem _root_.solution (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LatV D)
    (he : F0.e = D.sp.hypE) (hs : IsSplit D F0 Λ) (σ : (D.sp.X 0).V)
    (hσ : σ ∈ L0X D Λ (lf D F0)) : D.sp.iXY 0 σ ∈ Λ := by
  have h1 : D.sp.iXY 0 σ ∈ Lrep Λ (lf D F0) ⊔ toO (hS D) (Xsp (lf D F0)) := hσ.1.1
  obtain ⟨l, hl, x, hx, hlx⟩ := Submodule.mem_sup.1 h1
  have hX : Xsp (lf D F0) = Submodule.span D.host.E (Set.range D.sp.hypE) := by
    rw [← he]; rfl
  have hl1 : l ∈ XS D F0 ⊔ (Λ ⊓ toO (hS D) (Wb D)) ⊔ YS D := hs ▸ hl.1
  obtain ⟨l', hl', y, hy, rfl⟩ := Submodule.mem_sup.1 hl1
  obtain ⟨xs, hxs, m, hm, rfl⟩ := Submodule.mem_sup.1 hl'
  have hxs' : xs ∈ Submodule.span D.host.E (Set.range D.sp.hypE) := by
    have : XS D F0 ≤ toO (hS D) (Submodule.span D.host.E (Set.range D.sp.hypE)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, c, -, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, by rw [he]⟩)
    exact this hxs
  have hy' : y ∈ Submodule.span D.host.E (Set.range D.sp.hypF) := by
    have : YS D ≤ toO (hS D) (Submodule.span D.host.E (Set.range D.sp.hypF)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, c, -, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, rfl⟩)
    exact this hy
  have hx' : x ∈ Submodule.span D.host.E (Set.range D.sp.hypE) := hX ▸ hx
  have hm' := (mem_orth (hS D) _ m).1 hm.2
  have hmE : ∀ i, (hS D).hT (D.sp.hypE i) m = 0 := fun i =>
    hm' _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  have hmF : ∀ i, (hS D).hT (D.sp.hypF i) m = 0 := fun i =>
    hm' _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
  have hl2 := (mem_orth (hS D) _ _).1 hl.2
  have hy0 : y = 0 := by
    refine eq_zero_of_dual (hS D) _ _ D.sp.hyp_ef hy' fun i => ?_
    have h2 := hl2 (D.sp.hypE i) (by rw [hX]; exact Submodule.subset_span ⟨i, rfl⟩)
    have h3 : (hS D).hT (D.sp.hypE i) xs = 0 :=
      hT_zero _ (hT_span _ hxs' (by rintro _ ⟨j, rfl⟩; exact D.sp.hyp_ee j i))
    rwa [map_add, map_add, h3, hmE, zero_add, zero_add] at h2
  have hx0 : xs + x = 0 := by
    refine eq_zero_of_dual (hS D) D.sp.hypF D.sp.hypE (fun i j => ?_) (add_mem hxs' hx') fun i => ?_
    · rw [hT_symm, D.sp.hyp_ef]; by_cases hij : i = j <;> simp [hij, eq_comm]
    · have : xs + x = D.sp.iXY 0 σ - m := by rw [← hlx, hy0]; abel
      rw [this, map_sub, hmF, hT_zero _ (D.sp.hyp_orthX i σ).2, sub_zero]
  have : D.sp.iXY 0 σ = m := by
    rw [← hlx, hy0, show xs + m + 0 + x = (xs + x) + m by abel, hx0, zero_add]
  rw [this]; exact hm.1
end GlobalTheory.LoopC.WMem
