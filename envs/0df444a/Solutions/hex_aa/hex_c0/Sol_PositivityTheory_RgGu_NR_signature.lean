-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:40.154402+00:00
-- url     : https://prove2.me/submissions/4af172a2-72ed-4e2f-a5d1-336cb3f17730

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_6f.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_PosMkIff
import Theorems.hex_9b.hex_56.Thm_PositivityTheory_RgGu_NR_Sig_mk_gram
import Theorems.hex_44.hex_b8.Thm_PositivityTheory_RgGu_NR_Sig_gram_mk
import Theorems.hex_5d.hex_03.Thm_PositivityTheory_RgGu_NR_Sig_gram_smul
import Theorems.hex_21.hex_47.Thm_PositivityTheory_RgGu_NR_Sig_ker_bot
import Theorems.hex_54.hex_e3.Thm_PositivityTheory_RgGu_NR_Sig_uniq
import Theorems.hex_98.hex_fe.Thm_PositivityTheory_RgGu_NR_Sig_real_of
import Theorems.hex_7b.hex_31.Thm_PositivityTheory_RgGu_NR_Sig_pos_of
import Theorems.hex_25.hex_cd.Thm_PositivityTheory_RgGu_NR_Sig_pos_mk_iff
import Theorems.hex_57.hex_d6.Thm_PositivityTheory_RgGu_NR_Sig_pos_open
import Theorems.hex_66.hex_22.Thm_PositivityTheory_RgGu_NR_Sig_mk_smul
import Theorems.hex_c2.hex_60.Thm_PositivityTheory_RgGu_NR_Sig_herm_smul
import Theorems.hex_78.hex_3b.Thm_PositivityTheory_RgGu_NR_Sig_inv_smul
import Theorems.hex_ca.hex_48.Thm_PositivityTheory_RgGu_NR_Sig_normalize
import Theorems.hex_2b.hex_98.Thm_PositivityTheory_RgGu_NR_Sig_lim_form
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Filter Topology Module
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open Sig
set_option maxHeartbeats 800000
namespace PositivityTheory.RgGu.NR
theorem _root_.solution : Signature := by
  intro I W _ _ _ ι T hc hsim hex hpos _ s hs B hB hh hinv
  classical
  have hnt : Nontrivial W := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hB (by ext v w; simp [Subsingleton.elim v 0])
  have hpos_ne : ∀ B₀ : Sq W, Sig.Pos B₀ → B₀ ≠ 0 := by
    intro B₀ h e
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    have := h v hv
    rw [e] at this
    simp at this
  have re_smul : ∀ (c : ℂ) (z : ℂ), c.im = 0 → (c * z).re = c.re * z.re := by
    intro c z h
    simp [Complex.mul_re, h]
  let D : Set ℝ := {t | ∃ B₀ : Sq W, Sig.Herm B₀ ∧ Sig.Inv ι (T t) B₀ ∧ Sig.Pos B₀}
  let P : Set (Set.Ici (0 : ℝ)) := {x | x.1 ∈ D}
  have : PreconnectedSpace (Set.Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  have hcl : IsClosed P := by
    refine IsSeqClosed.isClosed fun x p hx hp => ?_
    have hsq : Tendsto (fun n => (x n).1) atTop (𝓝 p.1) := (continuous_subtype_val.tendsto p).comp hp
    choose B₁ hB1 hB2 hB3 using hx
    choose r hr hrn using fun k => normalize (B₁ k) (hpos_ne _ (hB3 k))
    obtain ⟨φ, M, hφ, hM, hlim, hinvM, hhM, hpt⟩ := lim_form ι T hc (fun n => (x n).1) p.1 hsq
      (fun k => (r k : ℂ) • B₁ k) (fun k => inv_smul (hB2 k) _) (fun k => herm_smul (hB1 k) _) hrn
    have hsd : ∀ v, 0 ≤ ((mk M : Sq W) v v).re := by
      intro v
      refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hpt v v)) (Eventually.of_forall fun k => ?_)
      show 0 ≤ (((r (φ k) : ℂ) • B₁ (φ k)) v v).re
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
      by_cases hv : v = 0
      · simp [hv]
      · exact (mul_pos (hr _) (hB3 _ v hv)).le
    have hne : (mk M : Sq W) ≠ 0 := by
      intro e
      have := gram_mk (W := W) M
      rw [e] at this
      have h0 : gram (0 : Sq W) = 0 := by funext i j; simp [gram]
      rw [h0] at this
      rw [← this] at hM
      simp at hM
    exact ⟨mk M, hhM, hinvM, pos_of _ hhM (ker_bot (hsim p.1 p.2) _ hne hinvM) hsd⟩
  have hop : IsClosed Pᶜ := by
    refine IsSeqClosed.isClosed fun x p hx hp => ?_
    intro hpD
    obtain ⟨B₀, h0h, h0i, h0p⟩ := hpD
    have hsq : Tendsto (fun n => (x n).1) atTop (𝓝 p.1) := (continuous_subtype_val.tendsto p).comp hp
    choose B₁ hB1 hB2 hB3 using fun k => hex (x k).1 (x k).2
    choose r hr hrn using fun k => normalize (B₁ k) (hB1 k)
    obtain ⟨φ, M, hφ, hM, hlim, hinvM, hhM, hpt⟩ := lim_form ι T hc (fun n => (x n).1) p.1 hsq
      (fun k => (r k : ℂ) • B₁ k) (fun k => inv_smul (hB3 k) _) (fun k => herm_smul (hB2 k) _) hrn
    have hne : (mk M : Sq W) ≠ 0 := by
      intro e
      have := gram_mk (W := W) M
      rw [e] at this
      have h0 : gram (0 : Sq W) = 0 := by funext i j; simp [gram]
      rw [h0] at this
      rw [← this] at hM
      simp at hM
    obtain ⟨c, hc⟩ := uniq (hsim p.1 p.2) B₀ (mk M) (hpos_ne _ h0p) h0i hinvM
    have hcr := real_of (hpos_ne _ h0p) h0h hhM c hc
    have hcim : c.im = 0 := by
      have := congrArg Complex.im hcr
      simp only [Complex.conj_im] at this
      linarith
    have hc0 : c.re ≠ 0 := by
      intro h
      apply hne
      have : c = 0 := Complex.ext h hcim
      rw [hc, this, zero_smul]
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < σ * c.re := by
      rcases lt_or_gt_of_ne hc0 with h | h
      · exact ⟨-1, by linarith⟩
      · exact ⟨1, by linarith⟩
    have hposM : ∀ y, y ≠ 0 → 0 < (qf ((σ : ℂ) • M) y y).re := by
      rw [← pos_mk_iff]
      intro v hv
      rw [mk_smul, hc, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, re_smul _ _ (by simp [hcim])]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hcim, mul_zero, sub_zero]
      exact mul_pos hσ (h0p v hv)
    have hev := (hlim.const_smul (σ : ℂ)).eventually (pos_open _ hposM)
    obtain ⟨k, hk⟩ := hev.exists
    apply hx (φ k)
    refine ⟨(σ : ℂ) • ((r (φ k) : ℂ) • B₁ (φ k)), herm_smul (herm_smul (hB2 _) _) σ, inv_smul (inv_smul (hB3 _) _) _, ?_⟩
    have hk' := (pos_mk_iff (W := W) _).2 hk
    rwa [← gram_smul, mk_gram] at hk'
  have hne : P.Nonempty := by
    obtain ⟨B₀, h1, h2, h3⟩ := hpos
    exact ⟨⟨0, Set.mem_Ici.2 le_rfl⟩, B₀, h1, h3, h2⟩
  have huniv := IsClopen.eq_univ ⟨hcl, isClosed_compl_iff.1 hop⟩ hne
  have hsD : s ∈ D := by
    have : (⟨s, hs⟩ : Set.Ici (0 : ℝ)) ∈ P := by rw [huniv]; trivial
    exact this
  obtain ⟨B₀, h0h, h0i, h0p⟩ := hsD
  obtain ⟨c, hc⟩ := uniq (hsim s hs) B₀ B (hpos_ne _ h0p) h0i hinv
  have hcr := real_of (hpos_ne _ h0p) h0h hh c hc
  have hcim : c.im = 0 := by
    have := congrArg Complex.im hcr
    simp only [Complex.conj_im] at this
    linarith
  have hval : ∀ v, (B v v).re = c.re * (B₀ v v).re := by
    intro v
    rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, re_smul _ _ hcim]
  have hc0 : c.re ≠ 0 := by
    intro h
    apply hB
    have : c = 0 := Complex.ext h hcim
    rw [hc, this, zero_smul]
  rcases lt_or_gt_of_ne hc0 with h | h
  · right
    intro v hv
    rw [hval]
    exact mul_neg_of_neg_of_pos h (h0p v hv)
  · left
    intro v hv
    rw [hval]
    exact mul_pos h (h0p v hv)
end PositivityTheory.RgGu.NR
