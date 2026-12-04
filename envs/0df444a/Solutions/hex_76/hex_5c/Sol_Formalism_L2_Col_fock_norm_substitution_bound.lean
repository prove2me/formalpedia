-- Prove2me | solution 1 for Formalism.L2.Col.fock_norm_substitution_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:14.288544+00:00
-- url     : https://prove2.me/submissions/76b04f28-708c-4246-bee4-3666d3bb36aa

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Theorems.hex_d4.hex_34.Thm_Formalism_L2_Col_fockN_lin_le
import Theorems.hex_ff.hex_dc.Thm_Formalism_L2_Col_blkE_of_hom
import Theorems.hex_cc.hex_f5.Thm_Formalism_L2_Col_blkE_blockAct
import Theorems.hex_cf.hex_07.Thm_Formalism_L2_Col_fockN_euler
import Theorems.hex_ba.hex_e6.Thm_Formalism_L2_Col_blkHom_pderiv
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_98.hex_cb.Thm_Formalism_L2_Col_hsN_nonneg
import Theorems.hex_92.hex_04.Thm_Formalism_L2_DIV_pderiv_blockAct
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
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (U : ι → Matrix (Fin n) (Fin n) ℂ) : ∀ (D : ℕ) (d : ι → ℕ), ∑ τ, d τ = D →
    ∀ F : MvPolynomial (ι × Fin n × Fin n) ℂ, BlockHomogeneous F d →
      fockN (Formalism.GradedWeylDivisibility.blockAct ℂ U F) ≤ (∏ τ, hsN (U τ) ^ d τ) * fockN F := by
  classical
  intro D
  induction D with
  | zero =>
    intro d hd F hF
    have hd0 : ∀ τ, d τ = 0 := fun τ => (Finset.sum_eq_zero_iff.1 hd) τ (Finset.mem_univ _)
    have hC : F = C (coeff 0 F) := by
      ext m
      rw [coeff_C]
      by_cases hm : 0 = m
      · rw [if_pos hm, hm]
      · rw [if_neg hm]
        by_contra h0
        apply hm
        ext v
        obtain ⟨τ, a, s⟩ := v
        have h1 := hF m h0 τ
        rw [hd0 τ, Finset.sum_eq_zero_iff] at h1
        have h2 := h1 a (Finset.mem_univ _)
        rw [Finset.sum_eq_zero_iff] at h2
        exact (h2 s (Finset.mem_univ _)).symm
    rw [hC, algHom_C]
    simp [hd0]
  | succ D ih =>
    intro d hd F hF
    obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, d τ₀ ≠ 0 := by
      by_contra h
      push_neg at h
      rw [Finset.sum_eq_zero fun τ _ => h τ] at hd
      omega
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hτ₀
    set d' : ι → ℕ := Function.update d τ₀ e with hd'
    have hsum : ∑ τ, d' τ = D := by
      have h1 := Finset.sum_update_of_mem (Finset.mem_univ τ₀) d e
      have h2 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ τ₀)
      rw [Finset.sdiff_singleton_eq_erase] at h1
      rw [hd', h1]
      omega
    have hprod : ∏ τ, hsN (U τ) ^ d τ = hsN (U τ₀) * ∏ τ, hsN (U τ) ^ d' τ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun τ => hsN (U τ) ^ d τ) (Finset.mem_univ τ₀),
        ← Finset.mul_prod_erase Finset.univ (fun τ => hsN (U τ) ^ d' τ) (Finset.mem_univ τ₀)]
      have e1 : ∏ τ ∈ Finset.univ.erase τ₀, hsN (U τ) ^ d' τ = ∏ τ ∈ Finset.univ.erase τ₀, hsN (U τ) ^ d τ :=
        Finset.prod_congr rfl fun τ hτ => by rw [hd', Function.update_of_ne (Finset.ne_of_mem_erase hτ)]
      rw [e1, hd', Function.update_self, he, pow_succ]
      ring
    set G := Formalism.GradedWeylDivisibility.blockAct ℂ U F with hG
    have hEG : blkE τ₀ G = ((e + 1 : ℕ) : ℂ) • G := by
      rw [hG, blkE_blockAct, blkE_of_hom hF τ₀, map_smul, he]
    have h1 := fockN_euler τ₀ G (e + 1) hEG
    have h2 := fockN_euler τ₀ F (e + 1) (by rw [blkE_of_hom hF τ₀, he])
    have h3 : ∀ a t, fockN (pderiv (τ₀, a, t) G) ≤
        (∑ b, ‖U τ₀ b a‖ ^ 2) * ∑ b, fockN (Formalism.GradedWeylDivisibility.blockAct ℂ U (pderiv (τ₀, b, t) F)) := by
      intro a t
      rw [hG, pderiv_blockAct]
      exact fockN_lin_le _ _
    have h4 : ∀ b t, fockN (Formalism.GradedWeylDivisibility.blockAct ℂ U (pderiv (τ₀, b, t) F)) ≤ (∏ τ, hsN (U τ) ^ d' τ) * fockN (pderiv (τ₀, b, t) F) :=
      fun b t => ih d' hsum _ (blkHom_pderiv hF τ₀ e he b t)
    have hP : 0 ≤ ∏ τ, hsN (U τ) ^ d' τ := Finset.prod_nonneg fun τ _ => pow_nonneg (hsN_nonneg _) _
    have h5 : ((e + 1 : ℕ) : ℝ) * fockN G ≤ ((e + 1 : ℕ) : ℝ) * ((∏ τ, hsN (U τ) ^ d τ) * fockN F) := by
      rw [← h1]
      calc ∑ a, ∑ t, fockN (pderiv (τ₀, a, t) G)
          ≤ ∑ a, ∑ t, (∑ b, ‖U τ₀ b a‖ ^ 2) * ∑ b, (∏ τ, hsN (U τ) ^ d' τ) * fockN (pderiv (τ₀, b, t) F) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun t _ => (h3 a t).trans
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => h4 b t) (Finset.sum_nonneg fun _ _ => by positivity))
        _ = (∑ a, ∑ b, ‖U τ₀ b a‖ ^ 2) * ((∏ τ, hsN (U τ) ^ d' τ) * ∑ t, ∑ b, fockN (pderiv (τ₀, b, t) F)) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
        _ = hsN (U τ₀) * ((∏ τ, hsN (U τ) ^ d' τ) * ∑ b, ∑ t, fockN (pderiv (τ₀, b, t) F)) := by
            unfold hsN
            rw [Finset.sum_comm, Finset.sum_comm (f := fun t b => fockN (pderiv (τ₀, b, t) F))]
        _ = _ := by rw [h2, hprod]; ring
    exact le_of_mul_le_mul_left h5 (by positivity)
end Formalism.L2.Col
