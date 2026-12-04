-- Prove2me | solution 1 for Formalism.L2.Col.mem_HJsym_iff_InJSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:54:12.63622+00:00
-- url     : https://prove2.me/submissions/7e9013a0-8020-454c-945b-c758d6aef2fa

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Theorems.hex_20.hex_15.Thm_Formalism_L2_Col_coarse_rep
import Theorems.hex_33.hex_19.Thm_Formalism_L2_Col_posSym_eq_symIdx
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_76.hex_59.Thm_Formalism_L2_Col_blockZero_val
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {κ : Type} [CommRing κ] {k' : Type} [Field k']
namespace Formalism.L2.Col
theorem _root_.solution (e : κ ≃+* k') {n k rS t j : ℕ} (ht : 0 < t) (hn : n ≤ k + 2 * rS + 1 + j * t + 1)
    (h : k + 2 * rS + 1 ≤ n) (M : GL (Fin n) κ) :
    M ∈ HJsym κ n k (k + 2 * rS + 1) t j rS h ↔
      Formalism.L2.Forms.InJSym k rS t false ((M : Matrix (Fin n) (Fin n) κ).map e) := by
  have hrS : k + rS ≤ k + 2 * rS + 1 := by omega
  have hlv : ∀ x : Fin n, Formalism.L2.Forms.lvSym k rS t x.val =
      if x.val < k + 2 * rS + 1 then symIdx k rS x.val else k + 2 * rS + 1 + (x.val - (k + 2 * rS + 1)) / t := by
    intro x
    unfold Formalism.L2.Forms.lvSym Formalism.L2.Forms.rSym
    rw [posSym_eq_symIdx]
  have hco : ∀ x : Fin n, coarse (k + 2 * rS + 1) (List.replicate j t) x.val =
      if x.val < k + 2 * rS + 1 then 0 else (x.val - (k + 2 * rS + 1)) / t + 1 := fun x => coarse_rep ht (by have := x.2; omega)
  have hsym : ∀ x : ℕ, x < k + 2 * rS + 1 → symIdx k rS x < k + 2 * rS + 1 := fun x hx => symIdx_lt hrS hx
  have z0 : ∀ a : κ, e a = 0 ↔ a = 0 := fun a => EmbeddingLike.map_eq_zero_iff
  have z1 : ∀ a : κ, e a = 1 ↔ a = 1 := fun a => ⟨fun h' => e.injective (by rw [h', map_one]), fun h' => by rw [h', map_one]⟩
  unfold HJsym
  rw [mem_HPar]
  constructor
  · rintro ⟨hB, h0⟩
    rw [mem_HPsymF_iff hrS] at h0
    obtain ⟨h1, h2, h3⟩ := h0
    refine ⟨fun x y hxy => ?_, fun x hx => ?_, fun x y hx hy => ?_, fun h' => absurd h' (by simp)⟩
    · rw [Matrix.map_apply, z0]
      rw [hlv, hlv] at hxy
      by_cases hx : x.val < k + 2 * rS + 1
      · by_cases hy : y.val < k + 2 * rS + 1
        · rw [if_pos hx, if_pos hy] at hxy
          have := h1 ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy
          rwa [blockZero_val] at this
        · rw [if_pos hx, if_neg hy] at hxy
          have := hsym x.val hx
          generalize (y.val - (k + 2 * rS + 1)) / t = q at hxy
          omega
      · apply hB
        show coarse (k + 2 * rS + 1) (List.replicate j t) y.val < coarse (k + 2 * rS + 1) (List.replicate j t) x.val
        rw [hco, hco, if_neg hx]
        rw [if_neg hx] at hxy
        by_cases hy : y.val < k + 2 * rS + 1
        · rw [if_pos hy]; generalize (x.val - (k + 2 * rS + 1)) / t = qx; omega
        · rw [if_neg hy] at hxy ⊢
          generalize (y.val - (k + 2 * rS + 1)) / t = qy at hxy ⊢
          generalize (x.val - (k + 2 * rS + 1)) / t = qx at hxy ⊢
          omega
    · rw [Matrix.map_apply, z1]
      have := h2 ⟨x.val, hx⟩
      rwa [blockZero_val] at this
    · rw [Matrix.map_apply, z0]
      have := h3 ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ hx hy
      rwa [blockZero_val] at this
  · rintro ⟨h1, h2, h3, _⟩
    have h1' : ∀ x y : Fin n, Formalism.L2.Forms.lvSym k rS t y.val < Formalism.L2.Forms.lvSym k rS t x.val →
        (M : Matrix (Fin n) (Fin n) κ) x y = 0 := fun x y hxy => (z0 _).mp (by rw [← Matrix.map_apply (f := e)]; exact h1 x y hxy)
    have hB : M ∈ blockUT n κ (k + 2 * rS + 1) (List.replicate j t) := by
      intro x y hxy
      apply h1'
      have hxy' : coarse (k + 2 * rS + 1) (List.replicate j t) y.val < coarse (k + 2 * rS + 1) (List.replicate j t) x.val := hxy
      rw [hco, hco] at hxy'
      rw [hlv, hlv]
      generalize hqy : (y.val - (k + 2 * rS + 1)) / t = qy at hxy' ⊢
      generalize hqx : (x.val - (k + 2 * rS + 1)) / t = qx at hxy' ⊢
      by_cases hx : x.val < k + 2 * rS + 1
      · rw [if_pos hx] at hxy'; split_ifs at hxy' <;> omega
      · rw [if_neg hx] at hxy' ⊢
        by_cases hy : y.val < k + 2 * rS + 1
        · rw [if_pos hy]; have := hsym y.val hy; omega
        · rw [if_neg hy] at hxy' ⊢
          omega
    refine ⟨hB, ?_⟩
    rw [mem_HPsymF_iff hrS]
    refine ⟨fun a b hab => ?_, fun a => ?_, fun a b ha hb => ?_⟩
    · rw [blockZero_val]
      apply h1'
      show Formalism.L2.Forms.lvSym k rS t b.val < Formalism.L2.Forms.lvSym k rS t a.val
      unfold Formalism.L2.Forms.lvSym Formalism.L2.Forms.rSym
      rw [if_pos b.2, if_pos a.2, posSym_eq_symIdx, posSym_eq_symIdx]
      exact hab
    · rw [blockZero_val]
      exact (z1 _).mp (by rw [← Matrix.map_apply (f := e)]; exact h2 (Fin.castLE h a) a.2)
    · rw [blockZero_val]
      exact (z0 _).mp (by rw [← Matrix.map_apply (f := e)]; exact h3 (Fin.castLE h a) (Fin.castLE h b) ha hb)
end Formalism.L2.Col
