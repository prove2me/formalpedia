-- Prove2me | solution 1 for P2M_GlobalTheory_FockTensor_exists_embedding__5fd7aa1205d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:55:48.242073+00:00
-- url     : https://prove2.me/submissions/7144e3f2-60f7-497d-859d-b58f38121af8

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficientStatement
import Definitions.hex_a4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHarishChandraDiscreteSeriesStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjectorStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPairStatement
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_69.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedActionsAdjointCasimirSymmetricStatement
import Definitions.hex_e2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryQuotientStatement
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormProportionalOfIrreducibleStatement
import Definitions.hex_1c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DenseRangeFiniteVectorsDiscreteSeriesStatement
import Definitions.hex_bf.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsometryIntertwinerOfDerivedActionStatement
import Definitions.hex_d0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorEmbeddingStatement
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSpaceContainsDiscreteSeriesTensor
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_FockTensor_map_mem_hwSub
import Theorems.hex_91.hex_e8.Thm_GlobalTheory_FockTensor_map_casimir
import Theorems.hex_99.hex_4f.Thm_GlobalTheory_FockTensor_exists_isHW
import Theorems.hex_5a.hex_9e.Thm_P2M_GlobalTheory_FockTensor_fock_bound__093d99efc0f8
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_T_dense_range_finite_vectors_discrete_series
import Theorems.hex_31.hex_38.Thm_GlobalTheory_T_derived_actions_adjoint_casimir_symmetric
import Theorems.hex_30.hex_4e.Thm_GlobalTheory_T_exists_injective_intertwiner_of_lowest_type
import Theorems.hex_95.hex_00.Thm_GlobalTheory_T_exists_isometry_intertwiner_of_derived_action
import Theorems.hex_e3.hex_95.Thm_GlobalTheory_T_exists_norm_eq_mul_of_finrank_hwSub_eq_one
import Theorems.hex_33.hex_67.Thm_GlobalTheory_T_exists_unitary_harishChandra_discreteSeries
import Theorems.hex_8b.hex_59.Thm_GlobalTheory_T_exists_unitary_module_quotient_of_invariant_inner
import Theorems.hex_1a.hex_dd.Thm_GlobalTheory_T_fock_derived_actions_tensor_members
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open GlobalTheory GlobalTheory.FockTensor
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MeasureTheory
variable {p q r s : ℕ} {T0 : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q}
  {T2 : GrpData r s}
namespace GlobalTheory.FockTensor
theorem _root_.solution (F : FockData T0 T1 T2) (hF : Continuous F.emb) (hrs : 1 ≤ r + s)
    (h7 : admQ7) (h8 : admQ8) (D' : DSRep T2) (lam' : Ix r s → ℚ) (hpar : IsParam lam')
    (hgap : GapGt lam' (((r + s : ℕ) : ℝ) ^ 3))
    (hone : Module.finrank ℂ ↥(hwSub D'.HK.act (blattner lam')) = 1)
    (hcas : ∀ y, casimir D'.HK.act y = (((normSq lam' - rhoSq (r + s) : ℚ)) : ℂ) • y)
    (hirr : IrrGK D'.HK) (P : F.H →L[ℂ] F.H)
    (hcomm : ∀ h x, F.π (1, h) (P x) = P (F.π (1, h) x)) (hPP : ∀ x, P (P x) = P x)
    (Φ : Pol p q r s) (hΦ : Φ ∈ hwSub (fockAct2 p q r s) (blattner lam')) (h0 : P (F.ι Φ) ≠ 0)
    (hcasΦ : P (F.ι (casimir (fockAct2 p q r s) Φ)) =
      (((normSq lam' - rhoSq (r + s) : ℚ)) : ℂ) • P (F.ι Φ)) :
    ∃ j : D'.U.H →ₗᵢ[ℂ] F.H, (∀ h y, j (D'.U.π h y) = F.π (1, h) (j y)) ∧ (∀ y, P (j y) = j y) ∧
      ∃ y, j y = P (F.ι Φ) := by
  let E : (polMod₂ p q r s).V →ₗ[ℂ] (fockU₂ F hF).H := P.toLinearMap ∘ₗ F.ι
  have hE : ∀ Y ∈ upq r s, ∀ Q, HasDerivAt (fun t : ℝ => (fockU₂ F hF).π (T2.expt (t • Y)) (E Q))
      (E (fockAct2 p q r s Y Q)) 0 := by
    intro Y hY Q
    have h2 := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((GlobalTheory.T.fock_derived_actions_tensor_members p q r s T0 T1 T2 F).2.2 Y hY Q)
    exact HasDerivAt.congr_of_eventuallyEq h2 (Filter.Eventually.of_forall fun u => hcomm _ _)
  have hadjE := (GlobalTheory.T.derived_actions_adjoint_casimir_symmetric r s T2 (fockU₂ F hF) _ _ _ _ E E hE hE).1
  obtain ⟨A, f, Eb, hfs, hEb, hEf, hf⟩ := GlobalTheory.T.exists_unitary_module_quotient_of_invariant_inner r s (polMod₂ p q r s) F.H E hadjE
  have hu : IsHW A.M.act (blattner lam') (f Φ) := by
    refine ⟨fun h => h0 ?_, map_mem_hwSub f hf hΦ⟩
    have := hEf Φ
    rw [h, map_zero] at this
    exact this.symm
  have hcu : casimir A.M.act (f Φ) = (((normSq lam' - rhoSq (r + s) : ℚ)) : ℂ) • f Φ := by
    apply hEb
    rw [← map_casimir f hf, map_smul, hEf, hEf]
    exact hcasΦ
  obtain ⟨v', hv'⟩ := exists_isHW hone
  obtain ⟨⟨M, ip, hi1, hi2, hi3⟩, hB⟩ := GlobalTheory.T.exists_unitary_harishChandra_discreteSeries r s T2 D'
  dsimp only at hB
  subst hB
  obtain ⟨e, -, hev, he⟩ := GlobalTheory.T.exists_injective_intertwiner_of_lowest_type h7 h8 r s lam' hpar hgap A ⟨D'.HK, ip, hi1, hi2, hi3⟩
    (f Φ) v' hu hv' hcu (hcas v') hirr
  let E₂ : D'.HK.V →ₗ[ℂ] (fockU₂ F hF).H := Eb ∘ₗ e
  have hE₂v : E₂ v' = P (F.ι Φ) := by
    show Eb (e v') = _
    rw [hev, hEf]; rfl
  have hpow : ∀ (Y : Mat r s) (y : D'.HK.V) (Q : Pol p q r s), e y = f Q → ∀ k : ℕ,
      e ((D'.HK.act Y ^ k) y) = f ((fockAct2 p q r s Y ^ k) Q) := by
    intro Y y Q h k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact (he _ _).trans ((congrArg _ ih).trans (hf _ _).symm)
  have hE₂ : ∀ Y ∈ upq r s, ∀ y, HasDerivAt
      (fun t : ℝ => (fockU₂ F hF).π (T2.expt (t • Y)) (E₂ y)) (E₂ (D'.HK.act Y y)) 0 := by
    intro Y hY y
    obtain ⟨Q, hQ⟩ := hfs (e y)
    have h1 : E₂ y = E Q := by
      show Eb (e y) = _
      rw [← hQ, hEf]
    have h2 : E₂ (D'.HK.act Y y) = E (fockAct2 p q r s Y Q) := by
      have := hpow Y y Q hQ.symm 1
      rw [pow_one, pow_one] at this
      exact (congrArg Eb this).trans (hEf _)
    rw [h1, h2]
    exact hE Y hY Q
  obtain ⟨c, hc⟩ := GlobalTheory.T.exists_norm_eq_mul_of_finrank_hwSub_eq_one r s D'.HK (blattner lam') D'.U.H F.H D'.ι E₂ hirr hone D'.ι_inj
    (GlobalTheory.T.derived_actions_adjoint_casimir_symmetric r s T2 D'.U _ _ _ _ D'.ι D'.ι D'.der D'.der).1
    (GlobalTheory.T.derived_actions_adjoint_casimir_symmetric r s T2 (fockU₂ F hF) _ _ _ _ E₂ E₂ hE₂ hE₂).1
  have hc0 : 0 < c := by
    have h1 := hc v'
    have h2 : 0 < ‖E₂ v'‖ := by rw [hE₂v]; exact norm_pos_iff.2 h0
    rw [h1] at h2
    by_contra hc0
    exact absurd h2 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc0) (norm_nonneg _)))
  have hbd : ∀ Y ∈ upq r s, ∀ y, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ k : ℕ,
      ‖D'.ι ((D'.HK.act Y ^ k) y)‖ ≤ C * ρ ^ k * (k.factorial : ℝ) := by
    intro Y _ y
    obtain ⟨Q, hQ⟩ := hfs (e y)
    obtain ⟨C, ρ, hC, hρ, hb⟩ := fock_bound₂ F Y Q
    refine ⟨c⁻¹ * ‖P‖ * C, ρ, by positivity, hρ, fun k => ?_⟩
    have h2 : E₂ ((D'.HK.act Y ^ k) y) = P (F.ι ((fockAct2 p q r s Y ^ k) Q)) :=
      (congrArg Eb (hpow Y y Q hQ.symm k)).trans (hEf _)
    have h3 := hc ((D'.HK.act Y ^ k) y)
    rw [h2] at h3
    have h4 := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb k) (norm_nonneg P))
    rw [h3] at h4
    calc _ = c⁻¹ * (c * ‖D'.ι ((D'.HK.act Y ^ k) y)‖) := by field_simp
      _ ≤ c⁻¹ * (‖P‖ * (C * ρ ^ k * (k.factorial : ℝ))) := by gcongr
      _ = _ := by ring
  have hden := GlobalTheory.T.dense_range_finite_vectors_discrete_series r s hrs T2 D' hirr.1 hbd
  obtain ⟨j, hj1, hj2⟩ := GlobalTheory.T.exists_isometry_intertwiner_of_derived_action r s hrs T2 D' (fockU₂ F hF) (((c⁻¹ : ℝ) : ℂ) • E₂) hden
    (fun y => by
      rw [LinearMap.smul_apply, norm_smul, hc, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hc0)]
      field_simp)
    (fun Y hY y => by
      simp only [LinearMap.smul_apply, map_smul]
      exact (hE₂ Y hY y).const_smul ((c⁻¹ : ℝ) : ℂ))
    hbd
  refine ⟨j, hj2, fun y => ?_, D'.ι ((c : ℂ) • v'), ?_⟩
  · refine DenseRange.induction_on (p := fun y => P (j y) = j y) hden y
      (isClosed_eq (P.continuous.comp j.continuous) j.continuous) fun y => ?_
    obtain ⟨Q, hQ⟩ := hfs (e y)
    have h1 : E₂ y = P (F.ι Q) := by
      show Eb (e y) = _
      rw [← hQ, hEf]; rfl
    rw [hj1, LinearMap.smul_apply, h1, map_smul, hPP]
  · rw [hj1, LinearMap.smul_apply, map_smul, hE₂v, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hc0.ne', Complex.ofReal_one, one_smul]
end GlobalTheory.FockTensor
