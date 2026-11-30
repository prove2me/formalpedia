-- Prove2me | solution 1 for GlobalTheory.RealApprox.mem_closure_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:00:00.688427+00:00
-- url     : https://prove2.me/submissions/effeefc5-42ee-427a-acb3-4204989cbe7b

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_e1.hex_2d.Thm_GlobalTheory_UnRep_WeakApprox_skewPart_smul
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
import Theorems.hex_c6.hex_e0.Thm_P2M_GlobalTheory_UnRep_WeakApprox_map_inv__258392d9c0ad
import Theorems.hex_9d.hex_03.Thm_P2M_GlobalTheory_UnRep_WeakApprox_map_smul___9facef897ec7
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


section
noncomputable section
namespace GlobalTheory.RealApprox
open scoped TensorProduct Matrix
private theorem cayley_preserves_form_of_skew {A : Type} [CommRing A] (σ : A →+* A) {n : ℕ} (G S V : Matrix (Fin n) (Fin n) A)
    (hS : Sᵀ * G + G * S.map σ = 0) (hV' : (1 + S) * V = 1) :
    ((1 - S) * V)ᵀ * G * ((1 - S) * V).map σ = G := by
  set φ : Matrix (Fin n) (Fin n) A →+* Matrix (Fin n) (Fin n) A := σ.mapMatrix with hφdef
  have hφ : ∀ M : Matrix (Fin n) (Fin n) A, M.map σ = φ M := fun _ => rfl
  simp only [hφ] at hS ⊢
  have hS' : Sᵀ * G = -(G * φ S) := eq_neg_of_add_eq_zero_left hS
  have e1 : (1 - S)ᵀ * G = G * φ (1 + S) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, hS', map_add, map_one]; noncomm_ring
  have e2 : (1 + S)ᵀ * G = G * φ (1 - S) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, hS', map_sub, map_one]; noncomm_ring
  have e3 : (1 + S) * ((1 - S) * V) = 1 - S := by
    rw [← mul_assoc, show (1 + S) * (1 - S) = (1 - S) * (1 + S) by noncomm_ring, mul_assoc, hV', mul_one]
  calc ((1 - S) * V)ᵀ * G * φ ((1 - S) * V) = Vᵀ * ((1 - S)ᵀ * G) * φ ((1 - S) * V) := by
        rw [Matrix.transpose_mul]; simp only [mul_assoc]
    _ = Vᵀ * G * φ ((1 + S) * ((1 - S) * V)) := by rw [e1, map_mul φ (1 + S)]; simp only [mul_assoc]
    _ = Vᵀ * G * φ (1 - S) := by rw [e3]
    _ = Vᵀ * ((1 + S)ᵀ * G) := by rw [e2]; simp only [mul_assoc]
    _ = ((1 + S) * V)ᵀ * G := by rw [Matrix.transpose_mul]; simp only [mul_assoc]
    _ = G := by rw [hV', Matrix.transpose_one, one_mul]
private theorem cayley_skew_and_inverse_of_preserves_form {A : Type} [CommRing A] (σ : A →+* A) {n : ℕ} (G h V : Matrix (Fin n) (Fin n) A)
    (t : A) (ht : 2 * t = 1) (hh : hᵀ * G * h.map σ = G) (hV : V * (1 + h) = 1) (hV' : (1 + h) * V = 1) :
    ((1 - h) * V)ᵀ * G + G * ((1 - h) * V).map σ = 0 ∧
    (1 + (1 - h) * V) * (t • (1 + h)) = 1 ∧
    (1 - (1 - h) * V) * (t • (1 + h)) = h := by
  set φ : Matrix (Fin n) (Fin n) A →+* Matrix (Fin n) (Fin n) A := σ.mapMatrix with hφdef
  have hφ : ∀ M : Matrix (Fin n) (Fin n) A, M.map σ = φ M := fun _ => rfl
  simp only [hφ] at hh ⊢
  obtain ⟨S, hSdef⟩ : ∃ S, S = (1 - h) * V := ⟨_, rfl⟩
  rw [← hSdef]
  have hS1 : S * (1 + h) = 1 - h := by rw [hSdef, mul_assoc, hV, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have hX : (1 + h)ᵀ * (Sᵀ * G + G * φ S) * φ (1 + h) = 0 := by
      have e0 : (1 + h)ᵀ * (Sᵀ * G + G * φ S) * φ (1 + h) =
          (S * (1 + h))ᵀ * G * φ (1 + h) + (1 + h)ᵀ * G * φ (S * (1 + h)) := by
        rw [Matrix.transpose_mul, map_mul]; noncomm_ring
      rw [e0, hS1, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, map_add, map_sub, map_one]
      have e : (1 - hᵀ) * G * (1 + φ h) + (1 + hᵀ) * G * (1 - φ h) =
          G + G - (hᵀ * G * φ h + hᵀ * G * φ h) := by noncomm_ring
      rw [e, hh, sub_self]
    have a : Vᵀ * (1 + h)ᵀ = 1 := by rw [← Matrix.transpose_mul, hV', Matrix.transpose_one]
    have b : φ (1 + h) * φ V = 1 := by rw [← map_mul, hV', map_one]
    calc Sᵀ * G + G * φ S = (Vᵀ * (1 + h)ᵀ) * (Sᵀ * G + G * φ S) * (φ (1 + h) * φ V) := by
          rw [a, b, one_mul, mul_one]
      _ = Vᵀ * ((1 + h)ᵀ * (Sᵀ * G + G * φ S) * φ (1 + h)) * φ V := by simp only [mul_assoc]
      _ = 0 := by rw [hX, mul_zero, zero_mul]
  · rw [Matrix.mul_smul]
    have e : (1 + S) * (1 + h) = 1 + 1 := by
      calc (1 + S) * (1 + h) = (1 + h) + S * (1 + h) := by noncomm_ring
        _ = 1 + 1 := by rw [hS1]; noncomm_ring
    rw [e, smul_add, ← add_smul, ← two_mul, ht, one_smul]
  · rw [Matrix.mul_smul]
    have e : (1 - S) * (1 + h) = h + h := by
      calc (1 - S) * (1 + h) = (1 + h) - S * (1 + h) := by noncomm_ring
        _ = h + h := by rw [hS1]; noncomm_ring
    rw [e, smul_add, ← add_smul, ← two_mul, ht, one_smul]
private theorem skew_component_is_skew {A : Type} [CommRing A] (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) A) (hG : (G.map σ)ᵀ = G) (hGu : IsUnit G.det) (X : Matrix (Fin n) (Fin n) A) :
    (GlobalTheory.UnRep.WeakApprox.skewPart σ G X)ᵀ * G + G * (GlobalTheory.UnRep.WeakApprox.skewPart σ G X).map σ = 0 := by
  have hP : GlobalTheory.UnRep.WeakApprox.skewPart σ G X = X - (G * X.map σ * G⁻¹)ᵀ := rfl
  have hinv : G⁻¹.map σ = (G.map σ)⁻¹ := (GlobalTheory.UnRep.WeakApprox.map_inv' σ G hGu).symm
  have hinvol : (X.map σ).map σ = X := by ext i j; simp [hσ]
  have hGG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGu
  have hGG' : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGu
  set φ : Matrix (Fin n) (Fin n) A →+* Matrix (Fin n) (Fin n) A := σ.mapMatrix with hφdef
  have hφ : ∀ M : Matrix (Fin n) (Fin n) A, M.map σ = φ M := fun _ => rfl
  have hT : ∀ M : Matrix (Fin n) (Fin n) A, φ Mᵀ = (φ M)ᵀ := fun M => by
    simp only [← hφ]; exact Matrix.transpose_map
  rw [hP]
  simp only [hφ] at hinv hinvol hG ⊢
  have hGinvT : (φ G⁻¹)ᵀ = G⁻¹ := by rw [hinv, Matrix.transpose_nonsing_inv, hG]
  rw [Matrix.transpose_sub, Matrix.transpose_transpose, map_sub, hT, map_mul, map_mul, hinvol,
    Matrix.transpose_mul, Matrix.transpose_mul, hG, hGinvT]
  have e1 : (Xᵀ - G * φ X * G⁻¹) * G + G * (φ X - G⁻¹ * (Xᵀ * G)) =
      Xᵀ * G - G * φ X * (G⁻¹ * G) + G * φ X - (G * G⁻¹) * (Xᵀ * G) := by noncomm_ring
  rw [e1, hGG, hGG']; noncomm_ring
private theorem skew_component_eq_add_self_of_skew {A : Type} [CommRing A] (σ : A →+* A) {n : ℕ} (G S : Matrix (Fin n) (Fin n) A)
    (hS : Sᵀ * G + G * S.map σ = 0) (hGu : IsUnit G.det) :
    GlobalTheory.UnRep.WeakApprox.skewPart σ G S = S + S := by
  have h1 : G * S.map σ = -(Sᵀ * G) := eq_neg_of_add_eq_zero_right hS
  show S - (G * S.map σ * G⁻¹)ᵀ = S + S
  rw [h1, neg_mul, mul_assoc, Matrix.mul_nonsing_inv _ hGu, mul_one, Matrix.transpose_neg,
    Matrix.transpose_transpose, sub_neg_eq_add]
private theorem smul_preserves_form_of_mul_conj_eq_one {A : Type} [CommRing A] (σ : A →+* A) {n : ℕ} (G : Matrix (Fin n) (Fin n) A)
    (μ : A) (hμ : μ * σ μ = 1) (X : Matrix (Fin n) (Fin n) A) (hX : Xᵀ * G * X.map σ = G) :
    (μ • X)ᵀ * G * (μ • X).map σ = G := by
  rw [Matrix.transpose_smul, GlobalTheory.UnRep.WeakApprox.map_smul'' σ μ X, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, hX, hμ, one_smul]
private theorem exists_norm_one_isUnit_det_one_add_smul {K R : Type} [Field K] [CharZero K] [CommRing R] [IsArtinianRing R]
    (ι : K →+* R) (c : K →+* K) (hc : ∀ x, c (c x) = x) (hne : ∃ z, c z ≠ z) {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R) : ∃ lam : K, lam * c lam = 1 ∧ IsUnit (1 + ι lam • g).det := by
  obtain ⟨z, hz⟩ := hne
  have hw : ∀ k : ℕ, (k : K) + z ≠ 0 := by
    intro k h
    apply hz
    have hz' : z = -(k : K) := by linear_combination h
    rw [hz', map_neg, map_natCast]
  have hcw : ∀ k : ℕ, c ((k : K) + z) ≠ 0 := by
    intro k h
    apply hw k
    have := congrArg c h
    rwa [hc, map_zero] at this
  set lam : ℕ → K := fun k => ((k : K) + z) / c ((k : K) + z) with hlamdef
  have hlam : ∀ k, lam k * c (lam k) = 1 := by
    intro k
    simp only [hlamdef, map_div₀, hc]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (hcw k) (hw k)), mul_comm]
  have hinj : Function.Injective lam := by
    intro a b hab
    simp only [hlamdef] at hab
    rw [div_eq_div_iff (hcw a) (hcw b)] at hab
    simp only [map_add, map_natCast] at hab
    have h0 : ((a : K) - b) * (c z - z) = 0 := by linear_combination hab
    rcases mul_eq_zero.1 h0 with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hz
  have hfin := IsArtinianRing.setOfPred_isMaximal_finite R
  have hbad : ∀ I ∈ {I : Ideal R | I.IsMaximal}, {k : ℕ | (1 + ι (lam k) • g).det ∈ I}.Finite := by
    intro I hI
    haveI : I.IsMaximal := hI
    letI := Ideal.Quotient.field I
    set π := Ideal.Quotient.mk I with hπ
    set p : Polynomial (R ⧸ I) := (1 + (Polynomial.X : Polynomial (R ⧸ I)) • (g.map π).map Polynomial.C).det
      with hpdef
    have hev : ∀ r : R, p.eval (π r) = π (1 + r • g).det := by
      intro r
      rw [hpdef, ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij] <;> ring
    have hp : p ≠ 0 := by
      intro h0
      have := hev 0
      rw [h0, Polynomial.eval_zero, zero_smul, add_zero, Matrix.det_one, map_one] at this
      exact zero_ne_one this
    have hroots := Polynomial.finite_setOfPred_isRoot hp
    have hinj' : Function.Injective (fun k => π (ι (lam k))) := (RingHom.injective (π.comp ι)).comp hinj
    refine (Set.Finite.preimage hinj'.injOn hroots).subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hk ⊢
    show p.eval (π (ι (lam k))) = 0
    rw [hev]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hk
  have hB := hfin.biUnion hbad
  obtain ⟨N, hN⟩ := hB.bddAbove
  refine ⟨lam (N + 1), hlam _, ?_⟩
  by_contra hu
  obtain ⟨I, hI, hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hu)
  have hm : N + 1 ∈ ⋃ I ∈ {I : Ideal R | I.IsMaximal}, {k : ℕ | (1 + ι (lam k) • g).det ∈ I} :=
    Set.mem_biUnion hI hmem
  exact Nat.not_succ_le_self N (hN hm)
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.RealApprox
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealApprox
open scoped TensorProduct Matrix
open GlobalTheory.UnRep.WeakApprox
namespace GlobalTheory.RealApprox
theorem _root_.solution {K R : Type} [Field K] [CharZero K] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsArtinianRing R] [Nontrivial R] (ι : K →+* R) (c : K →+* K) (σ : R →+* R)
    (hσι : ∀ x, σ (ι x) = ι (c x)) (hc : ∀ x, c (c x) = x) (hne : ∃ z, c z ≠ z) (hσ : ∀ x, σ (σ x) = x)
    (hσc : Continuous σ) (hd : DenseRange ι) (h1 : IsOpen {x : R | IsUnit x})
    (h2 : ∀ x : R, IsUnit x → ContinuousAt Ring.inverse x) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (hG : (G.map c)ᵀ = G) (hdet : G.det ≠ 0)
    (g : Matrix (Fin n) (Fin n) R) (hg : gᵀ * G.map ι * g.map σ = G.map ι) :
    g ∈ closure {m | ∃ γ : Matrix (Fin n) (Fin n) K, γᵀ * G * γ.map c = G ∧ m = γ.map ι} := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hdet
  have hdetmap : ∀ M : Matrix (Fin n) (Fin n) K, (M.map ι).det = ι M.det := fun M => (RingHom.map_det ι M).symm
  have hG'u : IsUnit (G.map ι).det := by rw [hdetmap]; exact hGu.map ι
  have hmapc : ∀ M : Matrix (Fin n) (Fin n) K, (M.map ι).map σ = (M.map c).map ι := by
    intro M; ext i j; simp [hσι]
  obtain ⟨lam, hlam, hu⟩ := exists_norm_one_isUnit_det_one_add_smul ι c hc hne g
  have hlam' : ι lam * σ (ι lam) = 1 := by rw [hσι, ← map_mul, hlam, map_one]
  have hh : (ι lam • g)ᵀ * G.map ι * (ι lam • g).map σ = G.map ι := smul_preserves_form_of_mul_conj_eq_one σ (G.map ι) (ι lam) hlam' g hg
  have hV : (1 + ι lam • g)⁻¹ * (1 + ι lam • g) = 1 := Matrix.nonsing_inv_mul _ hu
  have hV' : (1 + ι lam • g) * (1 + ι lam • g)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have ht : 2 * ι (2⁻¹ : K) = 1 := by rw [← map_ofNat ι 2, ← map_mul, mul_inv_cancel₀ h2K, map_one]
  have hσt : σ (ι (2⁻¹ : K)) = ι (2⁻¹ : K) := by rw [hσι, map_inv₀, map_ofNat]
  obtain ⟨hskew, hinvS, hcay⟩ := cayley_skew_and_inverse_of_preserves_form σ (G.map ι) (ι lam • g) _ (ι (2⁻¹ : K)) ht hh hV hV'
  set S := (1 - ι lam • g) * (1 + ι lam • g)⁻¹ with hSdef
  set t : R := ι (2⁻¹ : K) with htdef
  have hSu : IsUnit (1 + S).det := Matrix.isUnit_det_of_right_inverse hinvS
  have hSinv : (1 + S)⁻¹ = t • (1 + ι lam • g) := Matrix.inv_eq_right_inv hinvS
  have hPS : skewPart σ (G.map ι) (t • S) = S := by
    rw [skewPart_smul σ (G.map ι) t hσt S, skew_component_eq_add_self_of_skew σ (G.map ι) S hskew hG'u, smul_add, ← add_smul,
      ← two_mul, ht, one_smul]
  set Ψ : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R := fun A =>
    ι (c lam) • ((1 - skewPart σ (G.map ι) A) * (1 + skewPart σ (G.map ι) A)⁻¹) with hΨ
  have hΨA : Ψ (t • S) = g := by
    show ι (c lam) • ((1 - skewPart σ (G.map ι) (t • S)) * (1 + skewPart σ (G.map ι) (t • S))⁻¹) = g
    rw [hPS, hSinv, hcay, smul_smul, ← map_mul, mul_comm, hlam, map_one, one_smul]
  have hPc : Continuous (fun A : Matrix (Fin n) (Fin n) R => skewPart σ (G.map ι) A) := by
    show Continuous (fun A : Matrix (Fin n) (Fin n) R => A - (G.map ι * A.map σ * (G.map ι)⁻¹)ᵀ)
    exact continuous_id.sub (((continuous_const.matrix_mul (continuous_id.matrix_map hσc)).matrix_mul
      continuous_const).matrix_transpose)
  have hdetc : Continuous (fun A : Matrix (Fin n) (Fin n) R => (1 + skewPart σ (G.map ι) A).det) :=
    (continuous_const.add hPc).matrix_det
  set U := {A : Matrix (Fin n) (Fin n) R | IsUnit (1 + skewPart σ (G.map ι) A).det} with hUdef
  have hU : IsOpen U := hdetc.isOpen_preimage _ h1
  have hAU : t • S ∈ U := by
    show IsUnit (1 + skewPart σ (G.map ι) (t • S)).det
    rw [hPS]; exact hSu
  have hdense : DenseRange (fun A : Matrix (Fin n) (Fin n) K => A.map ι) :=
    DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => hd))
  have hcl : t • S ∈ closure (U ∩ Set.range (fun A : Matrix (Fin n) (Fin n) K => A.map ι)) :=
    Dense.open_subset_closure_inter hdense hU hAU
  have hΨc : ContinuousAt Ψ (t • S) := by
    have hinvc : ContinuousAt (fun A : Matrix (Fin n) (Fin n) R =>
        Ring.inverse (1 + skewPart σ (G.map ι) A).det) (t • S) :=
      ContinuousAt.comp (f := fun A : Matrix (Fin n) (Fin n) R => (1 + skewPart σ (G.map ι) A).det)
        (h2 _ hAU) hdetc.continuousAt
    have hic : ContinuousAt (fun A : Matrix (Fin n) (Fin n) R => (1 + skewPart σ (G.map ι) A)⁻¹) (t • S) := by
      simp only [Matrix.inv_def]
      exact hinvc.smul ((continuous_const.add hPc).matrix_adjugate.continuousAt)
    exact ContinuousAt.const_smul ((continuous_const.sub hPc).continuousAt.mul hic) (ι (c lam))
  have hmem := mem_closure_image hΨc hcl
  rw [hΨA] at hmem
  refine closure_mono ?_ hmem
  rintro _ ⟨A, ⟨hAU', A₀, rfl⟩, rfl⟩
  have hPmap : skewPart σ (G.map ι) (A₀.map ι) = (skewPart c G A₀).map ι := by
    show A₀.map ι - (G.map ι * (A₀.map ι).map σ * (G.map ι)⁻¹)ᵀ = (A₀ - (G * A₀.map c * G⁻¹)ᵀ).map ι
    rw [hmapc, map_inv' ι G hGu, ← Matrix.map_mul, ← Matrix.map_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.transpose_apply, map_sub]
  have eadd : ∀ M : Matrix (Fin n) (Fin n) K, (1 + M).map ι = 1 + M.map ι := fun M => by
    rw [Matrix.map_add ι (map_add ι), Matrix.map_one ι (map_zero ι) (map_one ι)]
  have esub : ∀ M : Matrix (Fin n) (Fin n) K, (1 - M).map ι = 1 - M.map ι := fun M => by
    rw [Matrix.map_sub ι (map_sub ι), Matrix.map_one ι (map_zero ι) (map_one ι)]
  have hS₀u : IsUnit (1 + skewPart c G A₀).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have hU0 : IsUnit (1 + skewPart σ (G.map ι) (A₀.map ι)).det := hAU'
    rw [hPmap, ← eadd, hdetmap, h0, map_zero] at hU0
    exact not_isUnit_zero hU0
  refine ⟨c lam • ((1 - skewPart c G A₀) * (1 + skewPart c G A₀)⁻¹), ?_, ?_⟩
  · refine smul_preserves_form_of_mul_conj_eq_one c G (c lam) (by rw [hc, mul_comm, hlam]) _ ?_
    exact cayley_preserves_form_of_skew c G (skewPart c G A₀) _ (skew_component_is_skew c hc G hG hGu A₀) (Matrix.mul_nonsing_inv _ hS₀u)
  · show ι (c lam) • ((1 - skewPart σ (G.map ι) (A₀.map ι)) * (1 + skewPart σ (G.map ι) (A₀.map ι))⁻¹) =
      (c lam • ((1 - skewPart c G A₀) * (1 + skewPart c G A₀)⁻¹)).map ι
    rw [hPmap, map_smul'' ι (c lam), Matrix.map_mul, ← map_inv' ι _ hS₀u, esub, eadd]
end GlobalTheory.RealApprox
