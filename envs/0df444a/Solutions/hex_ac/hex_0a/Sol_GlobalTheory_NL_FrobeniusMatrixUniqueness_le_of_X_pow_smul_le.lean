-- Prove2me | solution 1 for GlobalTheory.NL.FrobeniusMatrixUniqueness.le_of_X_pow_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:19:48.317991+00:00
-- url     : https://prove2.me/submissions/531aa543-3287-4118-b00b-6bb5f0227a84

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertXStatement
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation
import Theorems.hex_56.hex_d1.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_comb_mul
import Theorems.hex_f8.hex_f6.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_comb_smul
import Theorems.hex_fd.hex_26.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_comb_one
import Theorems.hex_ee.hex_f2.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_matrix_eq_of_comb
import Theorems.hex_81.hex_d1.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_coords
import Theorems.hex_d0.hex_eb.Thm_P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness__D_smulA_268db82339de
import Theorems.hex_69.hex_ff.Thm_P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness___smulA_996c2fcd4946
import Theorems.hex_07.hex_8c.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_X_pow_smul_cancel
import Theorems.hex_80.hex_14.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_gam_matrix
import Theorems.hex_0b.hex_5a.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_phi_matrix
import Theorems.hex_6a.hex_e7.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_phiinv_matrix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_eb.hex_32.Thm_P2M_GlobalTheory_NL_InvX__D_smulA_0bc98b081434
import Theorems.hex_95.hex_cc.Thm_P2M_GlobalTheory_Sandwich__D_smulA_af58782e419e
import Theorems.hex_f9.hex_75.Thm_P2M_GlobalTheory_TorsionBoundCompare__D_smulA_89a943bc94b3
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FrobeniusMatrixUniqueness
open Formalism.MainNotions.DeltaInvariantLattices
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace GlobalTheory.NL.FrobeniusMatrixUniqueness
theorem _root_.solution
    (hmat : ∀ (r a m m' : ℕ) (B G G₁ Pm P₁ P₁' : Matrix (Fin r) (Fin r) (LetA O n)),
      (∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : LetA O n)}) →
      (∀ i j, (G₁ - 1) i j ∈ Ideal.span {(letπ : LetA O n)}) →
      (W.X ^ a) • (G * B.map (W.γA W.gam)) = (W.γA W.gam W.X ^ a) • (B * G₁) →
      P₁ * P₁' = (W.Q ^ m') • (1 : Matrix (Fin r) (Fin r) (LetA O n)) →
      Pm * B.map W.φA = (W.Q ^ m) • (B * P₁) → ∀ i j, W.X ^ a ∣ B i j)
    {M M₁ : Submodule (LetA O n) (W.DD T)} {r : ℕ}
    (bM : Module.Basis (Fin r) (LetA O n) ↥M) (bM₁ : Module.Basis (Fin r) (LetA O n) ↥M₁)
    (hγ : ∀ x ∈ M, ∃ y ∈ M, W.γ T x - x = (letπ : LetA O n) • y)
    (hφ : ∀ x ∈ M, ∃ k : ℕ, W.Q ^ k • W.φD T x ∈ M)
    (hγ₁ : ∀ x ∈ M₁, ∃ y ∈ M₁, W.γ T x - x = (letπ : LetA O n) • y)
    (hφ₁ : ∀ x ∈ M₁, ∃ k : ℕ, W.Q ^ k • W.φD T x ∈ M₁)
    (hφinv₁ : ∀ y ∈ M₁, ∃ k : ℕ, W.Q ^ k • y ∈ φspan W T M₁)
    (a : ℕ) (ha : ∀ x ∈ M₁, W.X ^ a • x ∈ M) : M₁ ≤ M := by
  set b : Fin r → W.DD T := fun i => (bM i : W.DD T) with hbdef
  set b₁ : Fin r → W.DD T := fun i => (bM₁ i : W.DD T) with hb₁def
  have hbM : ∀ i, b i ∈ M := fun i => (bM i).2
  have hb₁M : ∀ i, b₁ i ∈ M₁ := fun i => (bM₁ i).2
  have li : LinearIndependent (LetA O n) b := bM.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
  have li₁ : LinearIndependent (LetA O n) b₁ :=
    bM₁.linearIndependent.map' M₁.subtype (Submodule.ker_subtype M₁)
  choose Bt hBt using fun j => coords bM (ha _ (hb₁M j))
  set Bm : Matrix (Fin r) (Fin r) (LetA O n) := Matrix.of fun i j => Bt j i with hBm
  have hB : ∀ j, W.X ^ a • b₁ j = ∑ i, Bm i j • b i := fun j => hBt j
  obtain ⟨Gm, hG1, hG⟩ := gam_matrix W T bM hγ
  obtain ⟨Gm₁, hG₁1, hG₁⟩ := gam_matrix W T bM₁ hγ₁
  obtain ⟨hM, F, hF⟩ := phi_matrix W T bM hφ
  obtain ⟨h₁, F₁, hF₁⟩ := phi_matrix W T bM₁ hφ₁
  obtain ⟨e, P', hP'⟩ := phiinv_matrix W T bM₁ hφinv₁
  have R1 : (W.X ^ a) • (Gm * Bm.map (W.γA W.gam)) = (W.γA W.gam W.X ^ a) • (Bm * Gm₁) := by
    refine matrix_eq_of_comb li fun j => ?_
    rw [comb_smul, comb_mul, comb_smul, comb_mul]
    have e1 : ∑ k, Bm.map (W.γA W.gam) k j • ∑ i, Gm i k • b i = W.γ T (W.X ^ a • b₁ j) := by
      rw [hB j, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [γ_smulA, ← hG k, Matrix.map_apply]
    have e2 : ∑ k, Gm₁ k j • ∑ i, Bm i k • b i = W.X ^ a • W.γ T (b₁ j) := by
      rw [hG₁ j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hB k, smul_comm]
    rw [e1, e2, γ_smulA, map_pow]
    exact smul_comm _ _ _
  have R2 : F₁ * P' = (W.Q ^ (h₁ + e)) • (1 : Matrix (Fin r) (Fin r) (LetA O n)) := by
    refine matrix_eq_of_comb li₁ fun j => ?_
    rw [comb_mul, comb_smul, comb_one]
    have e1 : ∑ k, P' k j • ∑ i, F₁ i k • b₁ i = W.Q ^ h₁ • ∑ k, P' k j • W.φD T (b₁ k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hF₁ k, smul_comm]
    rw [e1, hP' j, smul_smul, ← pow_add]
  have R3 : (W.Q ^ h₁ • F) * Bm.map W.φA = (W.Q ^ (a + hM)) • (Bm * F₁) := by
    refine matrix_eq_of_comb li fun j => ?_
    rw [Matrix.smul_mul, comb_smul, comb_mul, comb_smul, comb_mul]
    have e1 : ∑ k, Bm.map W.φA k j • ∑ i, F i k • b i = W.Q ^ hM • W.φD T (W.X ^ a • b₁ j) := by
      rw [hB j, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [φD_smulA, ← hF k, Matrix.map_apply, smul_comm]
    have e2 : ∑ k, F₁ k j • ∑ i, Bm i k • b i = W.X ^ a • W.Q ^ h₁ • W.φD T (b₁ j) := by
      rw [hF₁ j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hB k, smul_comm]
    rw [e1, e2, φD_smulA, map_pow, W.φA_X]
    simp only [smul_smul]
    congr 1
    ring
  have hdiv := hmat r a (a + hM) (h₁ + e) Bm Gm Gm₁ (W.Q ^ h₁ • F) F₁ P' hG1 hG₁1 R1 R2 R3
  choose d hd using hdiv
  have hb₁ : ∀ j, b₁ j ∈ M := by
    intro j
    have h' : W.X ^ a • b₁ j = W.X ^ a • ∑ i, d i j • b i := by
      rw [hB j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd i j, mul_smul]
    rw [X_pow_smul_cancel W T a h']
    exact M.sum_mem fun i _ => M.smul_mem _ (hbM i)
  intro x hx
  obtain ⟨c, rfl⟩ := coords bM₁ hx
  exact M.sum_mem fun j _ => M.smul_mem _ (hb₁ j)
end GlobalTheory.NL.FrobeniusMatrixUniqueness
