-- Prove2me | solution 1 for GlobalTheory.HolDict.FlowGS.flowGS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:49:51.593927+00:00
-- url     : https://prove2.me/submissions/ad61f675-c6de-4515-abce-f14f0412d360

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_5a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialNonneg
import Theorems.hex_ca.hex_91.Thm_GlobalTheory_HolDict_FlowGS_core
import Theorems.hex_1a.hex_3d.Thm_GlobalTheory_HolDict_FlowGS_prod_zpow_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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


section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.FlowGS
private theorem star_mulVec_dotProduct_mulVec_eq_conjTranspose {n : ℕ} (M N : Mt n) (v : Fin n → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (N *ᵥ (M *ᵥ v)) = star v ⬝ᵥ ((Mᴴ * N * M) *ᵥ v) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
private theorem unit_lemma_5 {n : ℕ} {Hm v : Mt n} (h : vᴴ * Hm * v = Hm) (hH : Hm.det ≠ 0) : IsUnit v.det := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul] at h1
  refine isUnit_iff_ne_zero.mpr fun h0 => hH ?_
  rw [← h1, h0, mul_zero]
end GlobalTheory.HolDict.FlowGS
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.FlowGS
namespace GlobalTheory.HolDict.FlowGS
theorem _root_.solution : ∀ (n : ℕ) (Hm : Mt n) (q : ℕ) (x₀ : Mt n), OrthFr Hm q x₀ → ∀ (w : Fin n → ℤ) (e : Fin n → ℂ), star e ⬝ᵥ Hm.mulVec e = 0 → ∀ u ∈ Formalism.QuantumDeterminants.UH Hm, ∃ (C : ℝ) (A : ℕ), ∀ t : ℝ, 0 ≤ t → ∃ u' ∈ Formalism.QuantumDeterminants.UH Hm, ∃ b, UpT b ∧ (1 - (t : ℂ) • vecMulVec e (star e ᵥ* Hm)) * u * x₀ = u' * x₀ * b ∧ ‖∏ a, b a a ^ w a‖ ≤ C * (1 + t) ^ A ∧ ∀ i, ‖(u'⁻¹.mulVec e) i‖ ^ 2 * (1 + t) ≤ C := by
  intro n Hm q x₀ hx w e he u hu
  obtain ⟨_, hX⟩ := hx
  have hS : x₀ᴴ * Hm * x₀ = -sgnM n q := by
    rw [hX, sgnM, Matrix.diagonal_neg]
  have hSdet : (sgnM n q).det ≠ 0 := by
    rw [sgnM, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro a _
    show ((ReciprocityTheory.ChartRestriction.G.FD.sgn q a : ℝ) : ℂ) ≠ 0
    unfold ReciprocityTheory.ChartRestriction.G.FD.sgn; split_ifs <;> norm_num
  have hd : (x₀ᴴ * Hm * x₀).det ≠ 0 := by
    rw [hS, Matrix.det_neg]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hSdet
  rw [Matrix.det_mul, Matrix.det_mul] at hd
  have hxu : IsUnit x₀.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd)
  have hHdet : Hm.det ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hd)
  have hxHu : IsUnit x₀ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hxu.star
  have hXu : IsUnit x₀ := (Matrix.isUnit_iff_isUnit_det x₀).mpr hxu
  have hXHu : IsUnit x₀ᴴ := (Matrix.isUnit_iff_isUnit_det _).mpr hxHu
  have hSH : (sgnM n q)ᴴ = sgnM n q := by
    rw [sgnM, Matrix.diagonal_conjTranspose]
    congr 1
    funext a
    first
    | exact Complex.conj_ofReal _
    | simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hHH : Hmᴴ = Hm := by
    have h1 : x₀ᴴ * Hmᴴ * x₀ = x₀ᴴ * Hm * x₀ := by
      have h2 := congrArg Matrix.conjTranspose hS
      rw [Matrix.conjTranspose_neg, hSH, ← hS] at h2
      rw [← h2]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    exact hXHu.mul_left_cancel (hXu.mul_right_cancel h1)
  have hu' : uᴴ * Hm * u = Hm := hu
  have huu : IsUnit u.det := unit_lemma_5 hu' hHdet
  obtain ⟨f, hf⟩ : ∃ f : Fin n → ℂ, f = u⁻¹ *ᵥ e := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : Fin n → ℂ, y = x₀⁻¹ *ᵥ f := ⟨_, rfl⟩
  have huf : u *ᵥ f = e := by rw [hf, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huu, Matrix.one_mulVec]
  have hxy : x₀ *ᵥ y = f := by rw [hyd, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hxu, Matrix.one_mulVec]
  have hSy : star y ⬝ᵥ (sgnM n q).mulVec y = 0 := by
    have hS' : sgnM n q = -(x₀ᴴ * Hm * x₀) := by rw [hS, neg_neg]
    rw [hS', Matrix.neg_mulVec, dotProduct_neg, ← star_mulVec_dotProduct_mulVec_eq_conjTranspose, hxy, ← hu', ← star_mulVec_dotProduct_mulVec_eq_conjTranspose, huf, he, neg_zero]
  obtain ⟨M, hM⟩ : ∃ M : Mt n, M = u * x₀ := ⟨_, rfl⟩
  have hMM : Mᴴ * (Hm * M) = -sgnM n q := by
    have h0 : x₀ᴴ * (uᴴ * Hm * u) * x₀ = -sgnM n q := by rw [hu', hS]
    rw [hM, ← h0]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hMMl : Mᴴ * Hm * M = -sgnM n q := by rw [Matrix.mul_assoc]; exact hMM
  have hMy : M *ᵥ y = e := by rw [hM, ← Matrix.mulVec_mulVec, hxy, huf]
  have he' : (star e ᵥ* Hm) ⬝ᵥ e = 0 := by rw [← Matrix.dotProduct_mulVec]; exact he
  have hVe : vecMulVec e (star e ᵥ* Hm) *ᵥ e = 0 := by
    rw [Matrix.vecMulVec_mulVec, he', MulOpposite.op_zero, zero_smul]
  have hVH : (vecMulVec e (star e ᵥ* Hm))ᴴ = vecMulVec (Hm *ᵥ e) (star e) := by
    rw [Matrix.conjTranspose_vecMulVec, Matrix.star_vecMul, star_star, hHH]
  have h1 : (vecMulVec e (star e ᵥ* Hm))ᴴ * Hm = vecMulVec (Hm *ᵥ e) (star e ᵥ* Hm) := by
    rw [hVH, Matrix.vecMulVec_mul]
  have h2 : Hm * vecMulVec e (star e ᵥ* Hm) = vecMulVec (Hm *ᵥ e) (star e ᵥ* Hm) := Matrix.mul_vecMulVec _ _ _
  have h3 : (vecMulVec e (star e ᵥ* Hm))ᴴ * (Hm * vecMulVec e (star e ᵥ* Hm)) = 0 := by
    rw [← Matrix.mul_assoc, h1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mulVec, he', MulOpposite.op_zero, zero_smul,
      Matrix.zero_vecMulVec]
  have expand : ∀ (c : ℂ) (P Q : Mt n),
      (1 - c • P) * Hm * (1 - c • Q) = Hm - c • (Hm * Q) - c • (P * Hm) + (c * c) • (P * (Hm * Q)) := by
    intro c P Q
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul,
      Matrix.mul_assoc]
    abel
  have ha : Mᴴ *ᵥ (Hm *ᵥ e) = -(sgnM n q *ᵥ y) := by
    rw [← hMy]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hMM, Matrix.neg_mulVec]
  have hb : star e ᵥ* Hm ᵥ* M = -(star y ᵥ* sgnM n q) := by
    rw [← hMy, Matrix.star_mulVec]
    simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [hMM, Matrix.vecMul_neg]
  have hMW : Mᴴ * vecMulVec (Hm *ᵥ e) (star e ᵥ* Hm) * M = vecMulVec (-(sgnM n q *ᵥ y)) (-(star y ᵥ* sgnM n q)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ha, hb]
  refine ⟨(1 + 2 * ∑ c, ‖y c‖ ^ 2) ^ (∑ a, (w a).natAbs) + ∑ i, (∑ j, ‖x₀ i j‖ ^ 2) * ∑ j, (‖y j‖ ^ 2 + 1),
    ∑ a, (w a).natAbs, ?_⟩
  intro t ht
  obtain ⟨b, hbU, hbS, hbd, hby⟩ := core n q y hSy t ht
  have hbdet : b.det ≠ 0 := by unfold UpT at hbU; exact hbU.1
  have hbu : IsUnit b.det := isUnit_iff_ne_zero.mpr hbdet
  obtain ⟨Z, hZ⟩ : ∃ Z : Mt n, Z = x₀ * b := ⟨_, rfl⟩
  have hZu : IsUnit Z.det := by rw [hZ, Matrix.det_mul]; exact hxu.mul hbu
  have hZHu : IsUnit Zᴴ.det := by rw [Matrix.det_conjTranspose]; exact hZu.star
  obtain ⟨G, hGd⟩ : ∃ G : Mt n, G = 1 - (t : ℂ) • vecMulVec e (star e ᵥ* Hm) := ⟨_, rfl⟩
  have hct : star (t : ℂ) = t := Complex.conj_ofReal t
  have hGe : G *ᵥ e = e := by
    rw [hGd, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hVe, smul_zero, sub_zero]
  have h2t : ((2 * t : ℝ) : ℂ) = (t : ℂ) + (t : ℂ) := by push_cast; ring
  have hGHG : Gᴴ * Hm * G = Hm - ((2 * t : ℝ) : ℂ) • vecMulVec (Hm *ᵥ e) (star e ᵥ* Hm) := by
    rw [hGd, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hct, expand, h3, smul_zero,
      add_zero, h2, h1, h2t, add_smul, sub_sub]
  have hKK : (G * M)ᴴ * Hm * (G * M) =
      -(sgnM n q + ((2 * t : ℝ) : ℂ) • vecMulVec (sgnM n q *ᵥ y) (star y ᵥ* sgnM n q)) := by
    calc (G * M)ᴴ * Hm * (G * M) = Mᴴ * (Gᴴ * Hm * G) * M := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Mᴴ * Hm * M - ((2 * t : ℝ) : ℂ) • (Mᴴ * vecMulVec (Hm *ᵥ e) (star e ᵥ* Hm) * M) := by
          rw [hGHG, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by
          rw [hMMl, hMW, Matrix.neg_vecMulVec, Matrix.vecMulVec_neg, neg_neg]
          abel
  have hZZ : Zᴴ * Hm * Z = -(sgnM n q + ((2 * t : ℝ) : ℂ) • vecMulVec (sgnM n q *ᵥ y) (star y ᵥ* sgnM n q)) := by
    rw [← hbS]
    calc Zᴴ * Hm * Z = bᴴ * (x₀ᴴ * Hm * x₀) * b := by
          rw [hZ]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hS, mul_neg, neg_mul]
  have hKZ : (G * M)ᴴ * Hm * (G * M) = Zᴴ * Hm * Z := hKK.trans hZZ.symm
  obtain ⟨U, hUd⟩ : ∃ U : Mt n, U = G * M * Z⁻¹ := ⟨_, rfl⟩
  have hUH : Uᴴ * Hm * U = Hm := by
    calc Uᴴ * Hm * U = Z⁻¹ᴴ * ((G * M)ᴴ * Hm * (G * M)) * Z⁻¹ := by
          rw [hUd]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Z⁻¹ᴴ * (Zᴴ * Hm * Z) * Z⁻¹ := by rw [hKZ]
      _ = Hm := by
          rw [Matrix.conjTranspose_nonsing_inv]
          simp only [Matrix.mul_assoc]
          rw [Matrix.mul_nonsing_inv _ hZu, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hZHu]
  have hUu : IsUnit U.det := unit_lemma_5 hUH hHdet
  have hUxb : U * x₀ * b = G * M := by
    rw [hUd, Matrix.mul_assoc (G * M * Z⁻¹) x₀ b, ← hZ, Matrix.nonsing_inv_mul_cancel_right _ _ hZu]
  obtain ⟨v, hvd⟩ : ∃ v : Fin n → ℂ, v = x₀ *ᵥ (b *ᵥ y) := ⟨_, rfl⟩
  have hUv : U *ᵥ v = e := by
    rw [hvd, Matrix.mulVec_mulVec y x₀ b, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUxb, ← Matrix.mulVec_mulVec,
      hMy, hGe]
  have hinv : U⁻¹ *ᵥ e = v := by
    rw [← hUv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUu, Matrix.one_mulVec]
  have hC2 : 0 ≤ ∑ i, (∑ j, ‖x₀ i j‖ ^ 2) * ∑ j, (‖y j‖ ^ 2 + 1) := by positivity
  have hC1 : 0 ≤ (1 + 2 * ∑ c, ‖y c‖ ^ 2) ^ (∑ a, (w a).natAbs) := by positivity
  refine ⟨U, hUH, b, hbU, ?_, ?_, ?_⟩
  · rw [← hGd, hUxb, hM, Matrix.mul_assoc]
  · refine (prod_zpow_le (fun a => b a a) w ((1 + 2 * ∑ c, ‖y c‖ ^ 2) * (1 + t)) hbd).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC2) (pow_nonneg (by linarith) _)
  · intro i
    rw [hinv]
    have hvi : v i = ∑ j, x₀ i j * (b *ᵥ y) j := by rw [hvd]; rfl
    have hn1 : ‖v i‖ ≤ ∑ j, ‖x₀ i j‖ * ‖(b *ᵥ y) j‖ := by
      rw [hvi]; exact (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    have hn2 : ‖v i‖ ^ 2 ≤ (∑ j, ‖x₀ i j‖ ^ 2) * ∑ j, ‖(b *ᵥ y) j‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hn1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hn3 : (∑ j, ‖(b *ᵥ y) j‖ ^ 2) * (1 + t) ≤ ∑ j, (‖y j‖ ^ 2 + 1) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hby j
    have hn4 : (∑ j, ‖x₀ i j‖ ^ 2) * ∑ j, (‖y j‖ ^ 2 + 1) ≤ ∑ i, (∑ j, ‖x₀ i j‖ ^ 2) * ∑ j, (‖y j‖ ^ 2 + 1) :=
      Finset.single_le_sum (f := fun i => (∑ j, ‖x₀ i j‖ ^ 2) * ∑ j, (‖y j‖ ^ 2 + 1))
        (fun i _ => show (0 : ℝ) ≤ (∑ j, ‖x₀ i j‖ ^ 2) * ∑ j, (‖y j‖ ^ 2 + 1) by positivity) (Finset.mem_univ i)
    have hX0 : 0 ≤ ∑ j, ‖x₀ i j‖ ^ 2 := by positivity
    calc ‖v i‖ ^ 2 * (1 + t) ≤ (∑ j, ‖x₀ i j‖ ^ 2) * (∑ j, ‖(b *ᵥ y) j‖ ^ 2) * (1 + t) :=
          mul_le_mul_of_nonneg_right hn2 (by linarith)
      _ = (∑ j, ‖x₀ i j‖ ^ 2) * ((∑ j, ‖(b *ᵥ y) j‖ ^ 2) * (1 + t)) := by ring
      _ ≤ (∑ j, ‖x₀ i j‖ ^ 2) * ∑ j, (‖y j‖ ^ 2 + 1) := mul_le_mul_of_nonneg_left hn3 hX0
      _ ≤ _ := hn4.trans (le_add_of_nonneg_left hC1)
end GlobalTheory.HolDict.FlowGS
