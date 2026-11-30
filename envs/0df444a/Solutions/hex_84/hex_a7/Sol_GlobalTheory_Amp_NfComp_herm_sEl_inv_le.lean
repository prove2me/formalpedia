-- Prove2me | solution 1 for GlobalTheory.Amp.NfComp.herm_sEl_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:08:20.695759+00:00
-- url     : https://prove2.me/submissions/f31a39e0-556b-4c35-a0e6-c105e69a07ea

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_94.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLeadingMinorMonomial
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormDetInnerLeOfDetEqOne
import Definitions.hex_bf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramSchmidtLengths
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_48.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedDualVectorPairingBoundedMajorant
import Theorems.hex_d1.hex_fc.Thm_GlobalTheory_Amp_NfComp_herm_iso
import Theorems.hex_67.hex_1a.Thm_GlobalTheory_Amp_NfComp_Hunit
import Theorems.hex_d0.hex_19.Thm_GlobalTheory_Amp_NfComp_G_inv
import Theorems.hex_85.hex_6a.Thm_GlobalTheory_Amp_NfComp_G_mul
import Theorems.hex_8e.hex_de.Thm_GlobalTheory_Amp_NfComp_herm_smul_left
import Theorems.hex_45.hex_37.Thm_GlobalTheory_Amp_NfComp_pluck_flag
import Theorems.hex_8a.hex_ee.Thm_GlobalTheory_Amp_NfComp_inv_e
import Theorems.hex_63.hex_2b.Thm_GlobalTheory_Amp_NfComp_sEl_mem
import Theorems.hex_75.hex_16.Thm_GlobalTheory_Amp_NfComp_sEl_pair
import Theorems.hex_34.hex_4e.Thm_GlobalTheory_Amp_NfComp_upperOff_ne
import Theorems.hex_ee.hex_43.Thm_GlobalTheory_Amp_NfComp_levi_diag_middle_mem_bessel_unitary_eucl
import Theorems.hex_6b.hex_5d.Thm_GlobalTheory_Amp_NfComp_Dmin_eq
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
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
import Theorems.hex_5c.hex_4c.Thm_GlobalTheory_Amp_LInv_lengths_basic
import Theorems.hex_b3.hex_d4.Thm_GlobalTheory_Amp_blockAnti_perm_partialProd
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NfComp
namespace GlobalTheory.Amp.NfComp
theorem _root_.solution : ∀ (k r j : ℕ) (hj : j ≤ r) (z z' : (Fin (2 * r + k + 1) → ℂ)), ∀ (g₀ : Mat k r) (β : Fin r → ℕ) (c : ℂ), inWb k r z → inWb k r z' → 0 < Tz k r z → IsNormal0 k r hj β c z z' g₀ → ∀ De R₀ : ℝ, DeOK k r z z' g₀ De → 1 ≤ R₀ → ∀ m ∈ UH (Hb k), ∀ (q : PSec k r j × (UToff β → ℂ)) (a : Fin r → ℝ), (∀ b, 0 < a b) → Sg2 k r z' (sEl k r j β q * (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m)) ≤ R₀ → Sg k r z (g₀ * (sEl k r j β q * (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m))) ≤ R₀ → ∀ b : Fin r, b.val < j → ∀ u : (Fin (2 * r + k + 1) → ℂ), eucl ((uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m)⁻¹ *ᵥ u) ≤ R₀ → ‖herm (Hpk k r) ((sEl k r j β q)⁻¹ *ᵥ bvec (esI k r b)) u‖ ≤ R₀ ^ (2 * r) * De := by
  intro k r j hj z z' g₀ β c hz hz' _ hN De R₀ hDe hR m hm q a ha hS' hS b hb u hu
  obtain ⟨hg, -, -, hβ, -, hX, -, hB⟩ := hN
  obtain ⟨w, hw, hwβ, hP⟩ := GlobalTheory.Amp.blockAnti_perm_partialProd j _ _ De hB hDe.1 (fun l hl h => by
    rw [← Dmin_eq hj z z'] at h ⊢
    exact hDe.2 _ (hl.trans hj) h)
  obtain ⟨hg1, he⟩ := levi_diag_middle_mem_bessel_unitary_eucl (r := r) hm a ha
  have hs := sEl_mem k r j β q
  have hlen : ∀ c : Fin r, (a c)⁻¹ ≤ R₀ := by
    intro c
    have hsS : sEl k r j β q ∈ Sset k r z' :=
      ⟨1, ⟨(uHGroup _ _ (Hunit k r)).1, by simp, by simp⟩, _, hs, (one_mul _).symm⟩
    have h1 := (((GlobalTheory.Amp.LInv.lengths_basic k r z' hz').1 _ hg1 _ hsS 1 ⟨(uHGroup _ _ (Hunit k r)).1, one_mem _⟩).1 c.castSucc)
    rw [mul_one, (GlobalTheory.Amp.LInv.lengths_basic k r z' hz').2.1 a ha m hm] at h1
    rw [← h1]
    refine le_trans ?_ hS'
    unfold Sg2
    exact (Finset.le_fold_max _).2 (Or.inr ⟨c.castSucc, Finset.mem_univ _, le_max_left _ _⟩)
  set s := sEl k r j β q with hsdef
  set g₁ := uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m with hg₁
  set Z := (Zr k r g₀).submatrix (Fin.castLE hj) (Fin.castLE hj) with hZ
  obtain ⟨b₀, hb₀⟩ := w.surjective ⟨b.val, hb⟩
  have hn : b₀.val + 1 ≤ j := b₀.2
  set ι : Fin (b₀.val + 1) → Fin j := Fin.castLE hn with hι
  let y : Fin (b₀.val + 1) → Fin (2 * r + k + 1) → ℂ := fun i =>
    if i = Fin.last _ then u else bvec (eI k r (Fin.castLE hj (w (ι i))))
  have hp := pluck_flag (hn.trans hj) z hz _ (G_mul hg (G_mul hs.1 hg1)) R₀ hS (fun i => g₁⁻¹ *ᵥ y i) (by
    intro i
    simp only [y]
    split_ifs
    · exact hu
    · rw [he]; exact hlen _)
  have hent : ∀ i i' : Fin (b₀.val + 1),
      herm (Hpk k r) ((g₀ * (s * g₁))⁻¹ *ᵥ bvec (eI k r (Fin.castLE (hn.trans hj) i'))) (g₁⁻¹ *ᵥ y i) =
        star (Z (ι i') (w (ι i'))) * herm (Hpk k r) (s⁻¹ *ᵥ bvec (esI k r (Fin.castLE hj (w (ι i'))))) (y i) := by
    intro i i'
    have h := inv_e hj hg (ι i') (w (ι i')) (hX _ (ι i').2).1 fun c hc => (hw _ _).1 hc
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      herm_iso (G_inv hg1)]
    change herm _ (s⁻¹ *ᵥ (g₀⁻¹ *ᵥ bvec (eI k r (Fin.castLE hj (ι i'))))) _ = _
    rw [h, Matrix.mulVec_smul, herm_smul_left]
    rfl
  simp only [hent] at hp
  rw [Matrix.det_of_lowerTriangular] at hp
  swap
  · intro i i' hii
    have hlt : i < i' := hii
    have hi : i ≠ Fin.last _ := (hlt.trans_le (Fin.le_last _)).ne
    simp only [Matrix.of_apply, y, if_neg hi]
    rw [sEl_pair]
    refine mul_eq_zero_of_right _ (star_eq_zero.2 ?_)
    by_contra h0
    rcases upperOff_ne hβ _ _ _ h0 with h | h
    · exact hlt.ne' (Fin.castLE_injective hn (w.injective (Fin.castLE_injective hj h)))
    · have h1 := hwβ (ι i); have h2 := hwβ (ι i')
      rw [h1, h2] at h
      exact absurd (hβ (show Fin.castLE hj (ι i) ≤ Fin.castLE hj (ι i') from hlt.le)) (not_le.2 h)
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, norm_mul, norm_prod, norm_star] at hp
  have hlast : ∏ i : Fin (b₀.val + 1),
      ‖herm (Hpk k r) (s⁻¹ *ᵥ bvec (esI k r (Fin.castLE hj (w (ι i))))) (y i)‖ =
      ‖herm (Hpk k r) (s⁻¹ *ᵥ bvec (esI k r b)) u‖ := by
    rw [Finset.prod_eq_single (Fin.last _)]
    · have : ι (Fin.last _) = b₀ := rfl
      simp only [y, if_true, this, hb₀]
      rfl
    · intro i _ hi
      simp only [y, if_neg hi]
      rw [sEl_pair]
      simp [upperOff, upper]
    · simp
  have hprod : ∏ i : Fin (b₀.val + 1), ‖Z (ι i) (w (ι i))‖ =
      ∏ a ∈ Finset.univ.filter (fun a : Fin j => a.val < b₀.val + 1), ‖Z a (w a)‖ := by
    refine Finset.prod_bij (fun i _ => ι i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩
    · intro i _ i' _ h; exact Fin.castLE_injective hn h
    · intro c hc
      exact ⟨⟨c.val, (Finset.mem_filter.1 hc).2⟩, Finset.mem_univ _, rfl⟩
    · intro i _; rfl
  rw [hlast, hprod] at hp
  have hP' := hP (b₀.val + 1)
  set P := ∏ a ∈ Finset.univ.filter (fun a : Fin j => a.val < b₀.val + 1), ‖Z a (w a)‖
  have hP0 : 0 < P := Finset.prod_pos fun a _ => norm_pos_iff.2 ((hw _ _).2 rfl)
  have hpow : R₀ ^ (b₀.val + 1) * R₀ ^ (b₀.val + 1) ≤ R₀ ^ (2 * r) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hR (by omega)
  calc _ ≤ R₀ ^ (2 * r) * P⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀' hP0]; exact hp.trans hpow
    _ ≤ _ := mul_le_mul_of_nonneg_left hP' (by positivity)
end GlobalTheory.Amp.NfComp
