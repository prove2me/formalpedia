-- Prove2me | solution 1 for Formalism.MainNotions.GramProductBounds.gram_product_le_height_bound_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:33:58.021963+00:00
-- url     : https://prove2.me/submissions/7ad20f1e-0f20-45c3-b6ce-486514103211

import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Theorems.hex_1c.hex_cc.Thm_Formalism_MainNotions_GramProductBounds_sizeZ_eq
import Theorems.hex_9c.hex_52.Thm_Formalism_MainNotions_GramProductBounds_absDl_le_Pt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_d6.hex_c6.Thm_Formalism_MainNotions_GramProductBounds_absDl_nonneg
import Theorems.hex_93.hex_6f.Thm_Formalism_MainNotions_GramProductBounds_one_le_prod_max
import Theorems.hex_df.hex_8d.Thm_Formalism_MainNotions_GramProductBounds_one_le_sizeZ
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
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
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
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.GramProductBounds
theorem _root_.solution (Z : GramM D) {b C CT : ℝ} (hb : 2 ≤ b) (h1T : 1 ≤ ((Tu D u : ℕ) : ℝ))
    (hT : ((Tu D u : ℕ) : ℝ) ≤ b ^ (CT * (D.R.m : ℝ))) (hT' : ((Tu D u' : ℕ) : ℝ) ≤ b ^ (CT * (D.R.m : ℝ)))
    (hr : 1 ≤ D.R.rS) (hC : 3 + 2 * |CT| ≤ C) : localGramProduct D u u' Z ≤ Cnt.HHZ D b C Z := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hH2 : 0 < b ^ (C * (D.R.m : ℝ) ^ 2) := Real.rpow_pos_of_pos hb0 _
  have hβ1 : 1 ≤ b ^ (CT * (D.R.m : ℝ)) := h1T.trans hT
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hP1 : ∀ τ, 1 ≤ Pt D b C Z τ := fun τ => one_le_prod_max _ _
  have hr1 : D.R.rS + 1 ∈ Finset.Icc 1 (D.R.rS + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hr0 : D.R.rS ∈ Finset.Icc 1 (D.R.rS + 1) := Finset.mem_Icc.2 ⟨hr, by omega⟩

  have hG : ∀ τ, |Cnt.Gz D (Tu D u) (Tu D u') Z τ| ≤
      2 * (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2) * Pt D b C Z τ) ^ 2 := by
    intro τ
    have ha0 := absDl_nonneg D Z (D.R.rS + 1) τ
    have hd0 := absDl_nonneg D Z D.R.rS τ
    have ha := absDl_le_Pt D (C := C) hb0 Z τ hr1
    have hd := absDl_le_Pt D (C := C) hb0 Z τ hr0
    have hX0 : 0 ≤ (b ^ (C * (D.R.m : ℝ) ^ 2) * Pt D b C Z τ) ^ 2 := sq_nonneg _
    have ha2 := pow_le_pow_left₀ ha0 ha 2
    have hd2 := pow_le_pow_left₀ hd0 hd 2
    have hc0 : 0 ≤ ((Tu D u : ℕ) : ℝ) * ((Tu D u' : ℕ) : ℝ) := by positivity
    have hc : ((Tu D u : ℕ) : ℝ) * ((Tu D u' : ℕ) : ℝ) ≤ (b ^ (CT * (D.R.m : ℝ))) ^ 2 := by
      rw [sq]; exact mul_le_mul hT hT' (Nat.cast_nonneg _) (by linarith)
    have hβ2 : 1 ≤ (b ^ (CT * (D.R.m : ℝ))) ^ 2 := one_le_pow₀ hβ1
    have hcd : ((Tu D u : ℕ) : ℝ) * ((Tu D u' : ℕ) : ℝ) * Cnt.absDl D Z D.R.rS τ ^ 2 ≤
        (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2) * Pt D b C Z τ) ^ 2 :=
      mul_le_mul hc hd2 (sq_nonneg _) (by positivity)
    have hcd0 : 0 ≤ ((Tu D u : ℕ) : ℝ) * ((Tu D u' : ℕ) : ℝ) * Cnt.absDl D Z D.R.rS τ ^ 2 := by positivity
    have hXβ : (b ^ (C * (D.R.m : ℝ) ^ 2) * Pt D b C Z τ) ^ 2 ≤
        (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2) * Pt D b C Z τ) ^ 2 :=
      le_mul_of_one_le_left hX0 hβ2
    have hβX : 0 ≤ (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2) * Pt D b C Z τ) ^ 2 := by positivity
    unfold Cnt.Gz
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Cnt.absDl D Z (D.R.rS + 1) τ)]

  have hprod : |∏ τ, Cnt.Gz D (Tu D u) (Tu D u') Z τ| ≤
      (2 * (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2) ^ D.R.f * (Cnt.sizeZ D b C Z) ^ 2 := by
    rw [Finset.abs_prod]
    calc (∏ τ, |Cnt.Gz D (Tu D u) (Tu D u') Z τ|)
        ≤ ∏ τ, 2 * (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2) * Pt D b C Z τ) ^ 2 :=
          Finset.prod_le_prod (fun τ _ => abs_nonneg _) (fun τ _ => hG τ)
      _ = _ := by
          rw [sizeZ_eq, ← D.what₂.card_Tau]
          simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow]
          ring

  have hexp : (2 * (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2) ^ D.R.f ≤
      (b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (C * (D.R.m : ℝ)) := by
    have e1 : 2 * (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2 ≤
        b ^ (1 + CT * (D.R.m : ℝ) * 2 + C * (D.R.m : ℝ) ^ 2 * 2) := by
      rw [Real.rpow_add hb0, Real.rpow_add hb0, Real.rpow_one, Real.rpow_mul hb0.le (CT * (D.R.m : ℝ)) 2,
        Real.rpow_mul hb0.le (C * (D.R.m : ℝ) ^ 2) 2, Real.rpow_two, Real.rpow_two]
      have : 0 ≤ (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2 := by positivity
      nlinarith
    have hCT : CT ≤ |CT| := le_abs_self CT
    have hCT0 : 0 ≤ |CT| := abs_nonneg CT
    have k1 : 4 ≤ C * (D.R.m : ℝ) - 2 := by nlinarith
    have k2 : 1 + 2 * |CT| * (D.R.m : ℝ) ≤ C * (D.R.m : ℝ) ^ 2 := by nlinarith
    have k3 : 1 + CT * (D.R.m : ℝ) * 2 + C * (D.R.m : ℝ) ^ 2 * 2 ≤ C * (D.R.m : ℝ) ^ 2 * (C * (D.R.m : ℝ)) := by
      have hCm2 : 0 ≤ C * (D.R.m : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc (2 * (b ^ (CT * (D.R.m : ℝ))) ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2) ^ D.R.f
        ≤ (b ^ (1 + CT * (D.R.m : ℝ) * 2 + C * (D.R.m : ℝ) ^ 2 * 2)) ^ D.R.f :=
          pow_le_pow_left₀ (by positivity) e1 _
      _ = b ^ ((1 + CT * (D.R.m : ℝ) * 2 + C * (D.R.m : ℝ) ^ 2 * 2) * D.R.f) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      _ ≤ b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f * (C * (D.R.m : ℝ))) := by
          apply Real.rpow_le_rpow_of_exponent_le hb1
          have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
          nlinarith
      _ = _ := Real.rpow_mul hb0.le _ _
  have hs1 := one_le_sizeZ D b C Z
  have h5 : (Cnt.sizeZ D b C Z) ^ 2 ≤ (Cnt.sizeZ D b C Z) ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
  have hg0 : 0 ≤ ((gS D : ℝ)⁻¹) ^ (D.R.m * D.R.f) := by positivity
  have hg : ((gS D : ℝ)⁻¹) ^ (D.R.m * D.R.f) ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 (Nat.cast_nonneg _)) (Nat.cast_inv_le_one (gS D))
  unfold localGramProduct Cnt.HHZ
  calc (∏ τ, Cnt.Gz D (Tu D u) (Tu D u') Z τ) * ((gS D : ℝ)⁻¹) ^ (D.R.m * D.R.f)
      ≤ |∏ τ, Cnt.Gz D (Tu D u) (Tu D u') Z τ| * ((gS D : ℝ)⁻¹) ^ (D.R.m * D.R.f) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hg0
    _ ≤ |∏ τ, Cnt.Gz D (Tu D u) (Tu D u') Z τ| := mul_le_of_le_one_right (abs_nonneg _) hg
    _ ≤ _ := hprod
    _ ≤ (b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (C * (D.R.m : ℝ)) * (Cnt.sizeZ D b C Z) ^ 2 :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
end Formalism.MainNotions.GramProductBounds
