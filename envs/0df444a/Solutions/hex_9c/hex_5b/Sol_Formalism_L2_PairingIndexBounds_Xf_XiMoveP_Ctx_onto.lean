-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:31:34.835046+00:00
-- url     : https://prove2.me/submissions/f9e3b928-65f6-4f60-aef7-e2f088808fe2

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_6b.hex_62.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sub_le__917b9117c8c1
import Theorems.hex_5a.hex_14.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_idem_norm
import Theorems.hex_57.hex_80.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_approxK
import Theorems.hex_e9.hex_ea.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_ip
import Theorems.hex_f6.hex_f0.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ip_bd
import Theorems.hex_01.hex_e6.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pz_mono
import Theorems.hex_7c.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pz_pos
import Theorems.hex_ff.hex_2e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mono
import Theorems.hex_36.hex_34.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mul
import Theorems.hex_01.hex_5e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_sub
import Theorems.hex_c4.hex_94.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_sum
import Theorems.hex_bd.hex_54.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_ppow
import Theorems.hex_8f.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_sub
import Theorems.hex_65.hex_02.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_change
import Theorems.hex_69.hex_84.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_coord
import Theorems.hex_bf.hex_a4.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_dc
import Theorems.hex_9e.hex_bb.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_bd_d
import Theorems.hex_bf.hex_89.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_bd_c
import Theorems.hex_65.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_of_mem
import Theorems.hex_7f.hex_ac.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_sub
import Theorems.hex_78.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_trans
import Theorems.hex_e8.hex_6b.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_memOf__a6aea8f20882
import Theorems.hex_3a.hex_35.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_lyc__dc5564628594
import Theorems.hex_83.hex_18.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_ly_PT
import Theorems.hex_48.hex_51.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_le_one_of_pow
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2c.hex_6c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_int_le_one
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Ctx
theorem _root_.solution (X : Ctx D cc δ p lam La₁ La b₁ b c d n ε Φ Np) {q : VC D N N'} (hq : q ∈ La) :
    ∃ y : Fin r → Fin (p ^ n), q - cv D cc δ b₁ (lyc D p n ε y) ∈ La₁ ∧
      cv D cc δ b₁ (lyc D p n ε y) ∈ La := by
  obtain ⟨ζ, hqζ, hζ⟩ := X.h.coord lam hq
  set ξ : Fin r → D.host.K := fun i => ∑ j, c i j * ζ j with hξdef
  have hqξ : q = cv D cc δ b₁ ξ := by rw [hqζ, cv_change X.hc]
  have hξ : ∀ i, Bd D lam (ξ i) n 0 := fun i =>
    (Bd.sum _ fun j _ => (X.bd_c i j).mul (hζ j).bd).mono (by omega) (by omega)
  have hpξ : ∀ i, Ip D lam ((p : D.host.K) ^ n * ξ i) := fun i =>
    (((Bd.ppow n).mul (hξ i)).mono (by omega) (by omega)).ip
  choose y hy using fun i => approxK D lam X.id _ (hpξ i)
  obtain ⟨he1, he, -⟩ := idem_norm D lam (by omega) X.id
  have hp0 : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hρ : ∀ i, Ip D lam ((ξ - lyc D p n ε y) i) := by
    intro i
    constructor
    · apply norm_le_one_of_pow (n := n)
      have e : (p : ℂ_[p]) ^ n * tK D lam ((ξ - lyc D p n ε y) i) =
          (tK D lam ((p : D.host.K) ^ n * ξ i) - ((y i : ℕ) : ℂ_[p])) -
            (tK D lam (ε : D.host.K) - 1) * ((y i : ℕ) : ℂ_[p]) := by
        simp only [Pi.sub_apply, lyc, map_sub, map_mul, map_inv₀, map_pow, map_natCast]
        field_simp
        ring
      rw [e]
      refine norm_sub_le' (hy i) ?_
      rw [norm_mul]
      have hn1 : ‖((y i : ℕ) : ℂ_[p])‖ ≤ 1 := by simpa using normC_int_le_one (p := p) ((y i : ℕ) : ℤ)
      calc _ ≤ (p : ℝ) ^ (-((2 * n + 2 : ℕ) : ℤ)) * 1 :=
            mul_le_mul he1 hn1 (norm_nonneg _) (pz_pos _).le
        _ ≤ _ := by rw [mul_one]; exact pz_mono (by push_cast; omega)
    · exact (((hξ i).sub ((lyc₂ X.id y i).mono le_rfl (by omega))).mono le_rfl le_rfl).2.trans
        (by simp)
  refine ⟨y, ?_, ?_⟩
  · rw [hqξ, ← cv_sub]
    apply X.h₁.memOf' lam hρ
    rw [cv_sub, ← hqξ]
    exact (PT.trans X.com1 (PT.of_mem hq)).sub (ly_PT X.h₁ ε y)
  · have hPT : PT p La (cv D cc δ b₁ (lyc D p n ε y)) := PT.trans X.com2 (ly_PT X.h₁ ε y)
    rw [cv_change X.hd] at hPT ⊢
    apply X.h.memOf' lam _ hPT
    intro j
    constructor
    · have e : ∑ i, d j i * lyc D p n ε y i = ζ j - ∑ i, d j i * (ξ - lyc D p n ε y) i := by
        rw [← X.dc ζ j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, hξdef]
        ring
      rw [e]
      have h2 : Bd D lam (∑ i, d j i * (ξ - lyc D p n ε y) i) (0 + 0) (n + 0) :=
        Bd.sum _ fun i _ => (X.bd_d j i).mul (hρ i).bd
      exact (((hζ j).bd.mono le_rfl (show (0 : ℤ) ≤ n + 0 by omega)).sub h2).1.trans (by simp)
    · have h2 : Bd D lam (∑ i, d j i * lyc D p n ε y i) (0 + n) (n + -((n : ℤ) + 2)) :=
        Bd.sum _ fun i _ => (X.bd_d j i).mul (lyc₂ X.id y i)
      exact (h2.mono le_rfl (show (n : ℤ) + -((n : ℤ) + 2) ≤ 0 by omega)).2.trans (by simp)
end Ctx
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
