-- Prove2me | solution 1 for GlobalTheory.Amp.SecBound.section_coord_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:18:13.494919+00:00
-- url     : https://prove2.me/submissions/9302d2b3-771a-4713-a1c6-b37a2b940027

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_ff.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedDualVectorPairingBoundedMajorantStatement
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_dd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelHeightBoundSection
import Theorems.hex_bc.hex_de.Thm_GlobalTheory_Amp_SecBound_midVec_wI
import Theorems.hex_9c.hex_80.Thm_GlobalTheory_Amp_SecBound_midVec_inWb
import Theorems.hex_03.hex_36.Thm_GlobalTheory_Amp_SecBound_herm_eI
import Theorems.hex_39.hex_4e.Thm_GlobalTheory_Amp_SecBound_herm_esI
import Theorems.hex_e1.hex_99.Thm_GlobalTheory_Amp_SecBound_herm_midVec
import Theorems.hex_3b.hex_d8.Thm_GlobalTheory_Amp_SecBound_herm_UH
import Theorems.hex_5a.hex_dd.Thm_GlobalTheory_Amp_SecBound_isUnit_det_of_UH
import Theorems.hex_d4.hex_bf.Thm_GlobalTheory_Amp_SecBound_norm_herm_Hb_le
import Theorems.hex_6a.hex_2b.Thm_GlobalTheory_Amp_SecBound_eucl_le_of_herm
import Theorems.hex_e0.hex_fc.Thm_GlobalTheory_Amp_SecBound_xVec_eI
import Theorems.hex_d8.hex_b7.Thm_GlobalTheory_Amp_SecBound_yVec_esI
import Theorems.hex_95.hex_64.Thm_GlobalTheory_Amp_SecBound_xVec_out
import Theorems.hex_e4.hex_bf.Thm_GlobalTheory_Amp_SecBound_yVec_out
import Theorems.hex_16.hex_15.Thm_GlobalTheory_Amp_SecBound_inv_mulVec_esI
import Theorems.hex_3a.hex_97.Thm_GlobalTheory_Amp_SecBound_eucl_levi
import Theorems.hex_26.hex_df.Thm_GlobalTheory_Amp_SecBound_torus_le
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_a3.Thm_GlobalTheory_Amp_Rad_radical
import Theorems.hex_5c.hex_af.Thm_GlobalTheory_Amp_UEmb_uEmb_hom
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_T_moved_dual_vector_pairing_bounded_majorant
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.SecBound
variable {k r : ℕ}
namespace GlobalTheory.Amp.SecBound
theorem _root_.solution (k r j : ℕ) (hj : j ≤ r) (z z' : (Fin (2 * r + k + 1) → ℂ)) (g₀ : Mat k r) (β : Fin r → ℕ) (c : ℂ)
    (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z) (hN : IsNormal0 k r hj β c z z' g₀) (De R₀ : ℝ)
    (hD : DeOK k r z z' g₀ De) (hR : 1 ≤ R₀) (m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hm : m ∈ UH (Hb k))
    (q : PSec k r j × (UToff β → ℂ)) (a : Fin r → ℝ) (ha : ∀ b, 0 < a b)
    (h1 : Sg2 k r z' (sEl k r j β q * (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m)) ≤ R₀)
    (h2 : Sg k r z (g₀ * (sEl k r j β q * (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m))) ≤ R₀) :
    (∀ p, ‖q.2 p‖ ≤ R₀ ^ (2 * r) * De) ∧ (∀ b, eucl (m⁻¹ *ᵥ q.1.1 b) ≤ R₀ ^ (2 * r) * De) ∧
      (∀ p, ‖q.1.2.1 p‖ ≤ 2 * r * (R₀ ^ (2 * r) * De) ^ 2) ∧ ∀ b, |q.1.2.2 b| ≤ 2 * r * (R₀ ^ (2 * r) * De) ^ 2 := by
  have key := GlobalTheory.T.moved_dual_vector_pairing_bounded_majorant k r j hj z z' g₀ β c hz hz' hT hN De R₀ hD hR m hm q a ha h1 h2
  have hM : 1 ≤ R₀ ^ (2 * r) * De := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hD.1
  generalize R₀ ^ (2 * r) * De = M at key hM ⊢
  obtain ⟨B, hB⟩ : ∃ B : Fin r → Fin (k + 1) → ℂ, B = fun a => if h : a.val < j then q.1.1 ⟨a, h⟩ else 0 := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix (Fin r) (Fin r) ℂ, S = skewM
    (fun p => if h : p.1.1.val < j then q.1.2.1 ⟨p, h⟩ else 0) (fun a => if h : a.val < j then q.1.2.2 ⟨a, h⟩ else 0) :=
    ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : Matrix (Fin r) (Fin r) ℂ, u = upperOff β q.2 := ⟨_, rfl⟩
  have hs : sEl k r j β q = pEl k r B S * uEmb k r u := by rw [hB, hSdef, hudef]; rfl
  have hS : Sᴴ = -S := hSdef ▸ (GlobalTheory.Amp.Rad.radical k r).2.1 _ _
  have hu1 := (GlobalTheory.Amp.UEmb.uEmb_hom k r).2.2.2 (fun p => if h : β p.1.1 ≠ β p.1.2 then q.2 ⟨p, h⟩ else 0)
  have hu : IsUnit u.det := by
    rw [hudef, upperOff, hu1.1]; exact isUnit_one
  have huN : uEmb k r u ∈ Nset k r := hudef ▸ hu1.2
  rw [hs] at key h1
  have hpN := (((GlobalTheory.Amp.Rad.radical k r).1 B S).2.2.2 hS).1
  have ht := torus_le hz' hpN huN ha hm h1
  have hl := eucl_levi (k := k) ha hm
  simp only [inv_mulVec_esI B hS hu] at key
  have hmm : m * m⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_of_UH hm)

  have k1 : ∀ b : Fin r, b.val < j → ∀ d, ‖u b d‖ ≤ M := by
    intro b hb d
    have hd := d.isLt
    have := key b hb _ ((hl.1 d).le.trans (ht d).1)
    rwa [herm_eI, Pi.add_apply, Pi.add_apply, yVec_esI, midVec_inWb _ _ (Or.inr (by simp only [esI]; omega)),
      xVec_out _ (by simp only [esI]; omega), add_zero, add_zero, norm_star] at this
  have c1 : ∀ p, ‖q.2 p‖ ≤ M := by
    intro p
    have hlt : p.1.1.1 < p.1.1.2 := p.1.2
    have hb : p.1.1.1.val < j := by
      by_contra hc
      have hlt' : p.1.1.1.val < p.1.1.2.val := hlt
      exact p.2 ((hN.2.2.2.2.1 _ _ (by omega)).2 (by omega))
    have := k1 _ hb p.1.1.2
    rw [hudef, upperOff, upper, dif_pos hlt, dif_pos p.2] at this
    exact this
  have k1' : ∀ b d, ‖u b d‖ ≤ M := by
    intro b d
    rw [hudef, upperOff, upper]
    split_ifs
    · exact c1 _
    · simpa using le_trans zero_le_one hM
    · simpa using hM
    · simpa using le_trans zero_le_one hM

  have k2 : ∀ b : Fin r, eucl (m⁻¹ *ᵥ B b) ≤ M := by
    intro b
    by_cases hb : b.val < j
    · refine eucl_le_of_herm _ (le_trans zero_le_one hM) fun w hw => ?_
      have := key b hb _ (((hl.2.2 w).le.trans hw).trans hR)
      rw [herm_midVec] at this
      have e : (fun l => (yVec k r (fun a => star (u b a)) + midVec k r (-B b) +
          xVec k r (u⁻¹ *ᵥ fun a => -S a b - herm (Hb k) (B b) (B a) / 2)) (wI k r l)) = -B b := by
        funext l
        have hl' := l.isLt
        rw [Pi.add_apply, Pi.add_apply, midVec_wI, yVec_out _ (by simp only [wI]; omega),
          xVec_out _ (by simp only [wI]; omega), zero_add, add_zero]
      rw [e] at this
      rw [← herm_UH hm, Matrix.mulVec_mulVec, hmm, Matrix.one_mulVec]
      simpa [herm, Matrix.mulVec_neg] using this
    · have : B b = 0 := by rw [hB]; exact dif_neg hb
      rw [this]
      simpa [eucl] using le_trans zero_le_one hM
  have k2' : ∀ b d, ‖herm (Hb k) (B b) (B d)‖ ≤ M ^ 2 := by
    intro b d
    have e : herm (Hb k) (B b) (B d) = herm (Hb k) (m⁻¹ *ᵥ B b) (m⁻¹ *ᵥ B d) := by
      rw [← herm_UH hm (m⁻¹ *ᵥ B b), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmm, Matrix.one_mulVec, Matrix.one_mulVec]
    rw [e, sq]
    exact (norm_herm_Hb_le _ _).trans (mul_le_mul (k2 b) (k2 d) (Real.sqrt_nonneg _) (le_trans zero_le_one hM))

  have k3 : ∀ b : Fin r, b.val < j → ∀ d, ‖S d b‖ ≤ 2 * r * M ^ 2 := by
    intro b hb d
    obtain ⟨x, hx⟩ : ∃ x : Fin r → ℂ, x = fun a => -S a b - herm (Hb k) (B b) (B a) / 2 := ⟨_, rfl⟩
    have hy : ∀ e, ‖(u⁻¹ *ᵥ x) e‖ ≤ M := by
      intro e
      have he := e.isLt
      have := key b hb _ ((hl.2.1 e).le.trans (ht e).2)
      rwa [herm_esI, Pi.add_apply, Pi.add_apply, xVec_eI, midVec_inWb _ _ (Or.inl (by simp only [eI]; omega)),
        yVec_out _ (by simp only [eI]; omega), zero_add, zero_add, ← hx] at this
    have hxd : ‖x d‖ ≤ r * M ^ 2 := by
      have e : x d = ∑ e, u d e * (u⁻¹ *ᵥ x) e := by
        conv_lhs => rw [← Matrix.one_mulVec x, ← Matrix.mul_nonsing_inv u hu, ← Matrix.mulVec_mulVec]
        rfl
      rw [e]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ e, ‖u d e * (u⁻¹ *ᵥ x) e‖ ≤ ∑ _e : Fin r, M ^ 2 := Finset.sum_le_sum fun e _ => by
            rw [norm_mul, sq]
            exact mul_le_mul (k1' d e) (hy e) (norm_nonneg _) (le_trans zero_le_one hM)
        _ = r * M ^ 2 := by simp
    have e : S d b = -(x d + herm (Hb k) (B b) (B d) / 2) := by rw [hx]; ring
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have h3 := k2' b d
    have h4 : 0 ≤ M ^ 2 := sq_nonneg _
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_two]
    nlinarith
  refine ⟨c1, fun b => ?_, fun p => ?_, fun b => ?_⟩
  · have := k2 b.1
    have e : B b.1 = q.1.1 b := by rw [hB]; exact dif_pos b.2
    rwa [e] at this
  · have hlt : p.1.1.1 < p.1.1.2 := p.1.2
    have := k3 _ p.2 p.1.1.2
    rw [hSdef, skewM, dif_neg (not_lt.2 hlt.le), dif_pos hlt, dif_pos p.2, norm_neg, norm_star] at this
    exact this
  · have := k3 _ b.2 b.1
    rw [hSdef, skewM, dif_neg (lt_irrefl _), dif_neg (lt_irrefl _), dif_pos b.2] at this
    simpa using this
end GlobalTheory.Amp.SecBound
