-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.SP.model_asymp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:32.395615+00:00
-- url     : https://prove2.me/submissions/2b06a2c5-0e70-4a45-aa1a-639ef07d2568

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_19.hex_d0.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_gauss_schwartz_bound
import Theorems.hex_87.hex_24.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_cpow_half_sq
import Theorems.hex_0d.hex_ea.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_sqrt_asymp
import Theorems.hex_5a.hex_40.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_norm_den_ge
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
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
open MeasureTheory Complex Filter
open scoped FourierTransform ContDiff SchwartzMap Real
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.SP
namespace Formalism.MainNotions.InterlacingSignCuts.SP
theorem _root_.solution (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      ‖(∫ v : ℝ, cexp (I * ((l : ℂ) * ((σ : ℂ) * (v : ℂ) ^ 2 / 2))) * η v) -
        ((√(2 * π / l) : ℝ) : ℂ) * cexp (I * (π * σ / 4)) * η 0‖ ≤ C / (l * √l) := by
  have hsm : ContDiff ℝ ∞ (fun v : ℝ => cexp ((v : ℂ) ^ 2 / 2) * η v) := by
    have h1 : ContDiff ℝ ∞ (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ ∞ (fun v : ℝ => cexp ((v : ℂ) ^ 2 / 2)) := ((h1.pow 2).div_const 2).cexp
    exact h2.mul hη
  have hcs : HasCompactSupport (fun v : ℝ => cexp ((v : ℂ) ^ 2 / 2) * η v) := hc.mul_left
  set g : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hsm with hg
  have hg0 : g 0 = η 0 := by simp [hg]
  set M : ℝ := ∫ ξ : ℝ, ‖ξ‖ ^ 2 * ‖(𝓕⁻ g) ξ‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun ξ => by positivity
  refine ⟨√(2 * π) * (2 * π ^ 2) * M + 2 * √π * ‖η 0‖, by positivity, fun l hl => ?_⟩
  have hl0 : 0 < l := by linarith
  set b : ℂ := (1 - I * σ * l) / 2 with hb
  have hbre : 0 < b.re := by
    rw [hb]; simp
  have hbn : l / 2 ≤ ‖b‖ := by
    rw [hb, norm_div]
    simp only [Complex.norm_ofNat]
    gcongr
    exact norm_den_ge σ l hσ hl0
  have hbpos : 0 < ‖b‖ := by linarith
  have hint : (∫ v : ℝ, cexp (I * ((l : ℂ) * ((σ : ℂ) * (v : ℂ) ^ 2 / 2))) * η v) =
      ∫ v : ℝ, cexp (-b * v ^ 2) * g v := by
    congr 1
    ext v
    have : g v = cexp ((v : ℂ) ^ 2 / 2) * η v := rfl
    rw [this, show cexp (-b * (v : ℂ) ^ 2) * (cexp ((v : ℂ) ^ 2 / 2) * η v) =
      (cexp (-b * (v : ℂ) ^ 2) * cexp ((v : ℂ) ^ 2 / 2)) * η v by ring, ← Complex.exp_add]
    congr 2
    rw [hb]; ring
  rw [hint]
  set A : ℂ := ((π : ℂ) / b) ^ (1 / 2 : ℂ) with hA
  have hAn : ‖A‖ ≤ √(2 * π / l) := by
    apply Real.le_sqrt_of_sq_le
    rw [← norm_pow, hA, cpow_half_sq, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [div_le_div_iff₀ hbpos hl0]
    nlinarith [Real.pi_pos]
  have h1 := gauss_schwartz_bound g b hbre
  rw [hg0] at h1
  have h2 := sqrt_asymp σ l hσ hl0
  rw [← hb, ← hA] at h2
  have hsl : 0 < √l := Real.sqrt_pos.2 hl0
  have hq : π ^ 2 / ‖b‖ ≤ 2 * π ^ 2 / l := by
    rw [div_le_div_iff₀ hbpos hl0]
    nlinarith [Real.pi_pos, sq_nonneg π]
  have h3 : ‖A‖ * (π ^ 2 / ‖b‖ * M) ≤ √(2 * π) * (2 * π ^ 2) * M / (l * √l) := by
    calc ‖A‖ * (π ^ 2 / ‖b‖ * M) ≤ √(2 * π / l) * (2 * π ^ 2 / l * M) := by gcongr
      _ = _ := by
        rw [Real.sqrt_div (by positivity)]
        field_simp
  calc ‖(∫ v : ℝ, cexp (-b * v ^ 2) * g v) - ((√(2 * π / l) : ℝ) : ℂ) * cexp (I * (π * σ / 4)) * η 0‖
      = ‖((∫ v : ℝ, cexp (-b * v ^ 2) * g v) - A * η 0) +
          (A - ((√(2 * π / l) : ℝ) : ℂ) * cexp (I * (π * σ / 4))) * η 0‖ := by congr 1; ring
    _ ≤ ‖(∫ v : ℝ, cexp (-b * v ^ 2) * g v) - A * η 0‖ +
          ‖A - ((√(2 * π / l) : ℝ) : ℂ) * cexp (I * (π * σ / 4))‖ * ‖η 0‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ √(2 * π) * (2 * π ^ 2) * M / (l * √l) + 2 * √π / (l * √l) * ‖η 0‖ := by
        gcongr
        exact h1.trans h3
    _ = _ := by ring
end Formalism.MainNotions.InterlacingSignCuts.SP
