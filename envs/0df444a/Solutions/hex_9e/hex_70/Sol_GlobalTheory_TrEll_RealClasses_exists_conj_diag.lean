-- Prove2me | solution 1 for GlobalTheory.TrEll.RealClasses.exists_conj_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:56.925691+00:00
-- url     : https://prove2.me/submissions/d3a6ea09-1797-4ab9-bfd8-711f758d8aee

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryTorusRealPlaceTensorEqComplexPowStatement
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_f3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosets
import Theorems.hex_73.hex_22.Thm_GlobalTheory_TrEll_RealClasses_permM_mul_diagonal
import Theorems.hex_76.hex_86.Thm_GlobalTheory_TrEll_RealClasses_conjTranspose_permM_mul
import Theorems.hex_37.hex_ec.Thm_GlobalTheory_TrEll_RealClasses_permM_gram
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_63.hex_bb.Thm_GlobalTheory_TrEll_RealTorus_PsiAll_apply
import Theorems.hex_58.hex_2f.Thm_GlobalTheory_TrEll_RealTorus_Psi_tmul
import Theorems.hex_e4.hex_66.Thm_GlobalTheory_TrEll_RealTorus_psiL_alpha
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.TrEll.RealTorus.PsiAll_apply
attribute [local simp] GlobalTheory.TrEll.RealTorus.Psi_tmul
attribute [local simp] GlobalTheory.TrEll.RealTorus.psiL_alpha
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
private lemma sign_lemma' (a : ℝ) (ha : a ≠ 0) :
    (Real.sqrt |a|)⁻¹ * a * (Real.sqrt |a|)⁻¹ = if 0 < a then 1 else -1 := by
  have hs : (Real.sqrt |a|)⁻¹ * (Real.sqrt |a|)⁻¹ = |a|⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg a)]
  calc (Real.sqrt |a|)⁻¹ * a * (Real.sqrt |a|)⁻¹ = a * ((Real.sqrt |a|)⁻¹ * (Real.sqrt |a|)⁻¹) := by ring
    _ = a * |a|⁻¹ := by rw [hs]
    _ = _ := by
      split_ifs with h
      · rw [abs_of_pos h, mul_inv_cancel₀ ha]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) ha), inv_neg, mul_neg, mul_inv_cancel₀ ha]
end Mat
section Bridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  {P : PPol σ r} {w : InfinitePlace F} {τ : EmbOver E w} {J : Matrix (Fin r) (Fin r) E}
  {Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ)}
end Bridge
end GlobalTheory.TrEll.RealClasses
end
end

set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.RealClasses
variable {r : ℕ}
namespace GlobalTheory.TrEll.RealClasses
theorem _root_.solution (ε : Fin r → Bool) (x : Fin r → ℝ) (hx : ∀ i, x i ≠ 0) (N : Matrix (Fin r) (Fin r) ℂ)
    (h : Nᴴ * Formalism.REAL.Jm ε * N = Matrix.diagonal fun i => (x i : ℂ)) (y : Equiv.Perm (Fin r))
    (hy : ε ∘ y = fun i => decide (0 < x i)) (m : Matrix (Fin r) (Fin r) ℂ) (c : Fin r → ℂ)
    (hm : m * N = N * Matrix.diagonal c) :
    ∃ G ∈ Formalism.MainNotions.S.UJset ε, G * m = Matrix.diagonal (fun i => c (y⁻¹ i)) * G := by
  classical
  have hPP : (permM y)ᴴ * permM y = 1 := conjTranspose_permM_mul y
  have hPP' : permM y * (permM y)ᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (y⁻¹ i)]
    · by_cases hij : i = j
      · subst hij
        simp [permM]
      · simp [permM, Matrix.one_apply, hij, Ne.symm hij]
    · intro k _ hk
      have hik : i ≠ y k := fun e => hk (by simp [e])
      simp [permM, hik]
    · simp
  let S : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => (((Real.sqrt |x i|)⁻¹ : ℝ) : ℂ)
  have hS : Sᴴ = S := by simp [S, Matrix.diagonal_conjTranspose]
  have hSxS : S * Matrix.diagonal (fun i => (x i : ℂ)) * S = Formalism.REAL.Jm (ε ∘ y) := by
    rw [hy]
    simp only [S, Matrix.diagonal_mul_diagonal, Formalism.REAL.Jm]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, sign_lemma' (x i) (hx i)]
    by_cases h0 : 0 < x i <;> simp [h0]
  let Q : Matrix (Fin r) (Fin r) ℂ := N * S * (permM y)ᴴ
  have hQ : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.REAL.Jm ε := by
    have e1 : Qᴴ * Formalism.REAL.Jm ε * Q = permM y * (S * (Nᴴ * Formalism.REAL.Jm ε * N) * S) * (permM y)ᴴ := by
      simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS, Matrix.mul_assoc]
    rw [e1, h, hSxS, ← permM_gram]
    calc permM y * ((permM y)ᴴ * Formalism.REAL.Jm ε * permM y) * (permM y)ᴴ
        = (permM y * (permM y)ᴴ) * Formalism.REAL.Jm ε * (permM y * (permM y)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε := by rw [hPP', Matrix.one_mul, Matrix.mul_one]
  have hDc : Matrix.diagonal c * (permM y)ᴴ = (permM y)ᴴ * Matrix.diagonal (fun i => c (y⁻¹ i)) := by
    calc Matrix.diagonal c * (permM y)ᴴ = (permM y)ᴴ * (permM y * Matrix.diagonal c) * (permM y)ᴴ := by
          rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
      _ = (permM y)ᴴ * Matrix.diagonal (fun i => c (y⁻¹ i)) * (permM y * (permM y)ᴴ) := by
          rw [permM_mul_diagonal]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPP', Matrix.mul_one]
  have hcS : Matrix.diagonal c * S = S * Matrix.diagonal c := by
    simp only [S, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  have hmQ : m * Q = Q * Matrix.diagonal (fun i => c (y⁻¹ i)) := by
    calc m * Q = (m * N) * S * (permM y)ᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = N * (Matrix.diagonal c * S) * (permM y)ᴴ := by rw [hm]; simp only [Matrix.mul_assoc]
      _ = N * S * (Matrix.diagonal c * (permM y)ᴴ) := by rw [hcS]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i => c (y⁻¹ i)) := by rw [hDc]; simp only [Q, Matrix.mul_assoc]
  have hJJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by
    simp only [Formalism.REAL.Jm, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    split_ifs <;> norm_num
  have hdet : IsUnit Q.det := by
    apply Matrix.isUnit_det_of_left_inverse (B := Formalism.REAL.Jm ε * Qᴴ * Formalism.REAL.Jm ε)
    calc Formalism.REAL.Jm ε * Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.REAL.Jm ε * (Qᴴ * Formalism.REAL.Jm ε * Q) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ, hJJ]
  refine ⟨Q⁻¹, ?_, ?_⟩
  · show (Q⁻¹)ᴴ * Formalism.REAL.Jm ε * Q⁻¹ = Formalism.REAL.Jm ε
    calc (Q⁻¹)ᴴ * Formalism.REAL.Jm ε * Q⁻¹ = (Q⁻¹)ᴴ * (Qᴴ * Formalism.REAL.Jm ε * Q) * Q⁻¹ := by rw [hQ]
      _ = (Q * Q⁻¹)ᴴ * Formalism.REAL.Jm ε * (Q * Q⁻¹) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε := by
          rw [Matrix.mul_nonsing_inv Q hdet, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · calc Q⁻¹ * m = Q⁻¹ * (m * Q) * Q⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hdet, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => c (y⁻¹ i)) * Q⁻¹ := by
          rw [hmQ]
          simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul]
end GlobalTheory.TrEll.RealClasses
