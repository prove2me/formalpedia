-- Prove2me | solution 1 for GlobalTheory.LoopV.Cong.main_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:57.40674+00:00
-- url     : https://prove2.me/submissions/3aa5f261-7e83-4d79-8d21-4fa8e930c6d7

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
import Theorems.hex_b0.hex_5c.Thm_GlobalTheory_LoopV_Cong_lo_det
import Theorems.hex_41.hex_f0.Thm_GlobalTheory_LoopV_Cong_lo_inv
import Theorems.hex_f8.hex_71.Thm_GlobalTheory_LoopV_Cong_lo_mulVec
import Theorems.hex_c9.hex_d9.Thm_GlobalTheory_LoopV_Cong_up_last
import Theorems.hex_c1.hex_30.Thm_GlobalTheory_LoopV_Cong_up_conjT
import Theorems.hex_2c.hex_32.Thm_GlobalTheory_LoopV_Cong_lo_conjT
import Theorems.hex_2a.hex_59.Thm_GlobalTheory_LoopV_Cong_up_diag
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_LoopV_Cong_AllInt_mul
import Theorems.hex_c4.hex_68.Thm_GlobalTheory_LoopV_Cong_AllInt_adj
import Theorems.hex_84.hex_25.Thm_GlobalTheory_LoopV_Cong_allInt_one
import Theorems.hex_bb.hex_e7.Thm_GlobalTheory_LoopV_Cong_AllInt_conjT
import Theorems.hex_f9.hex_3b.Thm_P2M_GlobalTheory_LoopV_Cong_herm__f7d35b5c2bb6
import Theorems.hex_9a.hex_ec.Thm_GlobalTheory_LoopV_Cong_exists_isom
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_LoopV_Cong_mem_unimod
import Theorems.hex_e4.hex_36.Thm_GlobalTheory_LoopV_Cong_int_smul_mem
import Theorems.hex_5e.hex_8e.Thm_GlobalTheory_LoopV_Cong_isAutLam_of_mapsTo
import Theorems.hex_01.hex_f0.Thm_GlobalTheory_LoopV_Cong_frame_cast
import Theorems.hex_a0.hex_c8.Thm_GlobalTheory_LoopV_Cong_comb_mem_X
import Theorems.hex_87.hex_3d.Thm_GlobalTheory_LoopV_Cong_flag_step
import Theorems.hex_4e.hex_17.Thm_GlobalTheory_LoopV_Cong_gramM_apply
import Theorems.hex_6d.hex_e7.Thm_GlobalTheory_LoopV_Cong_Dr1_eq
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_LoopV_Cong_gramM_det
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_LoopV_Cong_diag_cast
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_3d.hex_a7.Thm_GlobalTheory_SA_IsComp_add
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_SA_IsComp_congr
import Theorems.hex_ba.hex_e1.Thm_GlobalTheory_SA_IsPairMap_congr
import Theorems.hex_73.hex_8a.Thm_GlobalTheory_SA_IsSig_add
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_SA_IsSig_congr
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


section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
namespace GlobalTheory.LoopV.Cong
section Mat
variable {K : Type} [Field K] {r : ℕ}
variable [StarRing K]
end Mat
section Int
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
end Int
section Iso
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
end Iso
section Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T T' : E}
private lemma cancel_lemma {N : Type} [Fintype N] [DecidableEq N] {Mx : Matrix N N E} (hM : Mx.det ≠ 0)
    {w w' : N → E} (h : Mx *ᵥ w = Mx *ᵥ w') : w = w' := by
  have hU : IsUnit Mx.det := isUnit_iff_ne_zero.mpr hM
  have h1 := congrArg (fun t => Mx⁻¹ *ᵥ t) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU] using h1
end Lat
section Det
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Det
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.LoopV.Cong
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cong
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T T' : E}
namespace GlobalTheory.LoopV.Cong
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} (hΛ : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (F : LFlag S r T) (F' : LFlag S r T') (hF : ∀ b, frame F b ∈ Λ) (hF' : ∀ b, frame F' b ∈ Λ)
    (hG : Gval F F' ≠ 0) (hD : Dr1 F F' ≠ 0) {a M : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
    (ha : a ∈ stabU (ZhatL F F')) (hM : AllInt M) (haM : a - 1 = (Gval F F' * Dr1 F F') • M) :
    ∃ n ∈ NLam Λ F ∩ NLam Λ F', ∀ c, n (frame F' c) = ∑ i, a i c • frame F' i := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ZhatL F F' := ⟨_, rfl⟩
  rw [← hZ] at ha
  have hΛint : ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ (S.hT y x) := fun x hx => (mem_unimod hΛ x).1 hx
  have hZD : Z.det = Dr1 F F' := by rw [hZ, Dr1_eq]
  have hZdet : Z.det ≠ 0 := by rw [hZD]; exact hD
  have hZU : IsUnit Z.det := isUnit_iff_ne_zero.mpr hZdet
  have haU : IsUpUni a := ha.1
  obtain ⟨Lm, hLm⟩ : ∃ L, L = Z * a * Z⁻¹ := ⟨_, rfl⟩
  have hL : IsLoUni Lm := hLm ▸ ha.2
  have hLZ : Lm * Z = Z * a := by rw [hLm]; exact Matrix.nonsing_inv_mul_cancel_right _ _ hZU
  have hLU : IsUnit Lm.det := by rw [lo_det hL]; exact isUnit_one
  obtain ⟨b, hb⟩ : ∃ b, b = (Lm⁻¹)ᴴ := ⟨_, rfl⟩
  have hbU : IsUpUni b := hb ▸ lo_conjT (lo_inv hL)
  have hbZa : bᴴ * Z * a = Z := by
    rw [hb, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← hLZ, Matrix.nonsing_inv_mul_cancel_left _ _ hLU]
  have hAZb : aᴴ * Zᴴ * b = Zᴴ := by
    have h1 := congrArg Matrix.conjTranspose hbZa
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h1
  have ha_det : a.det = 1 := by
    have h1 := lo_det (up_conjT haU)
    rw [Matrix.det_conjTranspose] at h1
    simpa using congrArg star h1
  have haU' : IsUnit a.det := by rw [ha_det]; exact isUnit_one
  have hainv : a⁻¹ = a.adjugate := by rw [Matrix.inv_def, ha_det, Ring.inverse_one, one_smul]
  have hZinv : Z⁻¹ = (Z.det)⁻¹ • Z.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hLinv : Lm⁻¹ = Z * a.adjugate * Z⁻¹ := by
    rw [hLm, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hZU, hainv, Matrix.mul_assoc]
  have hadj_a : a.adjugate * a = 1 := by rw [← hainv]; exact Matrix.nonsing_inv_mul _ haU'
  have hL1 : Lm⁻¹ - 1 = (-Gval F F') • (Z * a.adjugate * M * Z.adjugate) := by
    rw [hLinv]
    calc Z * a.adjugate * Z⁻¹ - 1 = Z * a.adjugate * Z⁻¹ - Z * (a.adjugate * a) * Z⁻¹ := by
          rw [hadj_a, Matrix.mul_one, Matrix.mul_nonsing_inv _ hZU]
      _ = -(Z * a.adjugate * (a - 1) * Z⁻¹) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
          abel
      _ = (-Gval F F') • (Z * a.adjugate * M * Z.adjugate) := by
          rw [haM, hZinv, hZD]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← neg_smul]
          congr 1
          field_simp
  obtain ⟨v, hvdef⟩ : ∃ v : Fin (r + 1) ⊕ Fin (r + 1) → S.V, v = Sum.elim (frame F) (frame F') := ⟨_, rfl⟩
  have hΓ : ∀ p q, gramM F F' p q = S.hT (v p) (v q) := by rw [hvdef]; exact gramM_apply F F'
  have hΓdef : gramM F F' = fromBlocks (diagonal fun a => if a = Fin.last r then -T else 0) Z Zᴴ
      (diagonal fun a => if a = Fin.last r then -T' else 0) := by rw [hZ]; rfl
  have hv : ∀ p, v p ∈ Λ := by
    rw [hvdef]
    rintro (p | p)
    · exact hF p
    · exact hF' p
  have hΓH : (gramM F F')ᴴ = gramM F F' := by
    ext p q
    rw [Matrix.conjTranspose_apply, hΓ, hΓ, herm' (v p) (v q)]
  have hε : ((-1 : E) ^ (r + 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hGstar : star (Gval F F') = Gval F F' := by
    have h1 : star (gramM F F').det = (gramM F F').det := by rw [← Matrix.det_conjTranspose, hΓH]
    rw [gramM_det, star_mul', star_pow, star_neg, star_one] at h1
    exact mul_left_cancel₀ hε h1
  have hb1 : b - 1 = Gval F F' • -(Z * a.adjugate * M * Z.adjugate)ᴴ := by
    have h1 : b - 1 = (Lm⁻¹ - 1)ᴴ := by rw [hb, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [h1, hL1, Matrix.conjTranspose_smul, star_neg, hGstar, smul_neg, neg_smul]
  have ha1 : a - 1 = Gval F F' • (Dr1 F F' • M) := by rw [haM, mul_smul]
  have hΓint : AllInt (gramM F F') := fun p q => by rw [hΓ]; exact hΛint _ (hv q) _ (hv p)
  have hZint : AllInt Z := fun i j => by
    have h1 := hΓint (Sum.inl i) (Sum.inr j)
    rwa [hΓdef, Matrix.fromBlocks_apply₁₂] at h1
  have hGint : IsIntegral ℤ (Gval F F') := by
    have h1 : Gval F F' = (-1) ^ (r + 1) * (gramM F F').det := by
      rw [gramM_det, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [h1]
    exact (isIntegral_one.neg.pow _).mul hΓint.det
  have hDint : IsIntegral ℤ (Dr1 F F') := by rw [← hZD]; exact hZint.det
  have haint : AllInt a := by
    have h1 : a = 1 + (Gval F F' * Dr1 F F') • M := by rw [← haM]; abel
    rw [h1]
    intro i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (allInt_one i j).add ((hGint.mul hDint).mul (hM i j))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Z * a.adjugate * M * Z.adjugate := ⟨_, rfl⟩
  have hQint : AllInt Q := by rw [hQ]; exact ((hZint.mul haint.adj).mul hM).mul hZint.adj
  rw [← hQ] at hb1
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E,
      P = fromBlocks (-Qᴴ) 0 0 (Dr1 F F' • M) := ⟨_, rfl⟩
  have hPint : AllInt P := by
    rw [hP]
    rintro (i | i) (j | j)
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.neg_apply]; exact (hQint.conjT i j).neg
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; exact isIntegral_zero
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; exact isIntegral_zero
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]; exact hDint.mul (hM i j)
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E,
      A = fromBlocks b 0 0 a := ⟨_, rfl⟩
  have hAΓA : Aᴴ * gramM F F' * A = gramM F F' := by
    rw [hΓdef, hAdef, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [up_diag hbU, up_diag haU, hbZa, hAZb]
  have hΓdet : (gramM F F').det ≠ 0 := by rw [gramM_det]; exact mul_ne_zero hε hG
  have hΓU : IsUnit (gramM F F').det := isUnit_iff_ne_zero.mpr hΓdet
  obtain ⟨n, hniso, hn⟩ := exists_isom v (gramM F F') A hΓ hΓdet hAΓA
  have hnv : ∀ q, n (v q) = ∑ p, A p q • v p := by
    intro q
    rw [hn]
    have hcol : (fun p => S.hT (v p) (v q)) = gramM F F' *ᵥ Pi.single q 1 := by
      funext p
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hΓ]
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hΓU, Matrix.mul_one]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.sub_apply, Matrix.one_apply, sub_smul,
      Finset.sum_sub_distrib]
  have hnF' : ∀ c, n (frame F' c) = ∑ i, a i c • frame F' i := by
    intro c
    have h1 := hnv (Sum.inr c)
    simpa [hvdef, hAdef, Fintype.sum_sum_type] using h1
  have hnF : ∀ c, n (frame F c) = ∑ i, b i c • frame F i := by
    intro c
    have h1 := hnv (Sum.inl c)
    simpa [hvdef, hAdef, Fintype.sum_sum_type] using h1
  have hA1 : A - 1 = Gval F F' • P := by
    have h1 : A - 1 = fromBlocks (b - 1) 0 0 (a - 1) := by
      rw [hAdef]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    rw [h1, hP, Matrix.fromBlocks_smul, smul_zero, ← hb1, ← ha1]
  have hAG : (A - 1) * (gramM F F')⁻¹ = ((-1 : E) ^ (r + 1)) • (P * (gramM F F').adjugate) := by
    rw [hA1, Matrix.inv_def, Ring.inverse_eq_inv', gramM_det, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hG, mul_one, ← inv_pow, inv_neg, inv_one]
  have hcoef : AllInt ((A - 1) * (gramM F F')⁻¹) := by
    rw [hAG]
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (isIntegral_one.neg.pow _).mul ((hPint.mul hΓint.adj) i j)
  have hnΛ : ∀ x ∈ Λ, n x ∈ Λ := by
    intro x hx
    rw [hn]
    refine Λ.add_mem hx (Submodule.sum_mem _ fun p _ => int_smul_mem ?_ (hv p))
    rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact IsIntegral.sum _ fun q _ => (hcoef p q).mul (hΛint _ hx _ (hv q))
  have hAut : IsAutLam S Λ n := isAutLam_of_mapsTo hΛ hniso hnΛ
  have hcv : ∀ x, gramM F F' *ᵥ ((gramM F F')⁻¹ *ᵥ fun q => S.hT (v q) x) = fun q => S.hT (v q) x := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΓU, Matrix.one_mulVec]
  have hAm1 : A - 1 = fromBlocks (b - 1) 0 0 (a - 1) := by
    rw [hAdef]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hXe : ∀ i : Fin r, F.fl.e i ∈ Xsp F := fun i => by
    show F.fl.e i ∈ Submodule.span E (Set.range F.fl.e)
    exact Submodule.subset_span ⟨i, rfl⟩
  have hXe' : ∀ i : Fin r, F'.fl.e i ∈ Xsp F' := fun i => by
    show F'.fl.e i ∈ Submodule.span E (Set.range F'.fl.e)
    exact Submodule.subset_span ⟨i, rfl⟩
  have horthF : ∀ x ∈ orth S (Xsp F), n x - x ∈ Xsp F := by
    intro x hx
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    obtain ⟨u, hu⟩ : ∃ u, u = (gramM F F')⁻¹ *ᵥ fun q => S.hT (v q) x := ⟨_, rfl⟩
    have hGu : gramM F F' *ᵥ u = fun q => S.hT (v q) x := by rw [hu]; exact hcv x
    have hy : ∀ i : Fin r, (Z *ᵥ (u ∘ Sum.inr)) i.castSucc = 0 := by
      intro i
      have h1 := congrFun hGu (Sum.inl i.castSucc)
      rw [hΓdef, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, diag_cast, zero_add] at h1
      rw [h1]
      show S.hT (v (Sum.inl i.castSucc)) x = 0
      rw [hvdef, Sum.elim_inl, frame_cast]
      exact hx _ (hXe i)
    have hau : (a - 1) *ᵥ (u ∘ Sum.inr) = 0 := by
      have h2 : Z *ᵥ (a *ᵥ (u ∘ Sum.inr)) = Z *ᵥ (u ∘ Sum.inr) := by
        rw [Matrix.mulVec_mulVec, ← hLZ, ← Matrix.mulVec_mulVec, lo_mulVec hL _ hy]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, cancel_lemma hZdet h2, sub_self]
    rw [hn, add_sub_cancel_left, ← hu, Fintype.sum_sum_type, hAm1, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add, hau, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, hvdef, Pi.add_apply]
    exact comb_mem_X F _ (up_last hbU _)
  have horthF' : ∀ x ∈ orth S (Xsp F'), n x - x ∈ Xsp F' := by
    intro x hx
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    obtain ⟨u, hu⟩ : ∃ u, u = (gramM F F')⁻¹ *ᵥ fun q => S.hT (v q) x := ⟨_, rfl⟩
    have hGu : gramM F F' *ᵥ u = fun q => S.hT (v q) x := by rw [hu]; exact hcv x
    have hy : ∀ j : Fin r, (Zᴴ *ᵥ (u ∘ Sum.inl)) j.castSucc = 0 := by
      intro j
      have h1 := congrFun hGu (Sum.inr j.castSucc)
      rw [hΓdef, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, diag_cast, add_zero] at h1
      rw [h1]
      show S.hT (v (Sum.inr j.castSucc)) x = 0
      rw [hvdef, Sum.elim_inr, frame_cast]
      exact hx _ (hXe' j)
    have hbu : (b - 1) *ᵥ (u ∘ Sum.inl) = 0 := by
      have hZH : (Zᴴ).det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hZdet
      have haH : (aᴴ).det ≠ 0 := by rw [lo_det (up_conjT haU)]; exact one_ne_zero
      have h2 : aᴴ *ᵥ (Zᴴ *ᵥ (b *ᵥ (u ∘ Sum.inl))) = aᴴ *ᵥ (Zᴴ *ᵥ (u ∘ Sum.inl)) := by
        rw [lo_mulVec (up_conjT haU) _ hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAZb]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, cancel_lemma hZH (cancel_lemma haH h2), sub_self]
    rw [hn, add_sub_cancel_left, ← hu, Fintype.sum_sum_type, hAm1, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add, hbu, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, hvdef, Pi.add_apply]
    exact comb_mem_X F' _ (up_last haU _)
  exact ⟨n, ⟨⟨hAut, fun j => flag_step F n hbU hnF j, horthF⟩, ⟨hAut, fun j => flag_step F' n haU hnF' j, horthF'⟩⟩,
    hnF'⟩
end GlobalTheory.LoopV.Cong
