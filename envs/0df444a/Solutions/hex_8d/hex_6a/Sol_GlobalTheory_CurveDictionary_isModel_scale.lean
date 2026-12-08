-- Prove2me | solution 1 for GlobalTheory.CurveDictionary.isModel_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:54.177384+00:00
-- url     : https://prove2.me/submissions/8a27718c-1974-4215-ba0d-c445d1422f33

import Mathlib
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_f8.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CM4
import Definitions.hex_b3.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMRead
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_e8.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SecondLevelOfNorm
import Definitions.hex_35.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_FinalOfNRDense
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_51.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_HomotheticLatticeIntegralOf
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_8b.hex_a9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementL
import Definitions.hex_63.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelCondition
import Definitions.hex_2d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTranscendental
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLatticeSesquilinearFormIsHerm
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Theorems.hex_e5.hex_d0.Thm_GlobalTheory_CurveDictionary_scC_uinv
import Theorems.hex_7c.hex_9c.Thm_GlobalTheory_CurveDictionary_scale_weierstrass_a1
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_CurveDictionary_scale_weierstrass_a2
import Theorems.hex_9e.hex_3c.Thm_GlobalTheory_CurveDictionary_scale_weierstrass_a3
import Theorems.hex_f6.hex_8f.Thm_GlobalTheory_CurveDictionary_scale_weierstrass_a4
import Theorems.hex_1a.hex_8d.Thm_GlobalTheory_CurveDictionary_scale_weierstrass_a6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CurveDictionary
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.KerInert.ParameterChangeLemmas Formalism.L2.KerInert.IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CurveDictionary
theorem _root_.solution (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ) (C : WeierstrassCurve.VariableChange ℂ_[p])
    (hU : Formalism.MainNotions.GL3Theta.IsModelU lam Λ C) (ν : ℂ_[p]) (hν : ν ≠ 0) (hν1 : ‖ν‖ = 1)
    (hν12 : ν ^ 12 = (C • wModel lam Λ).Δ) : IsModel lam Λ (scC ν hν * C) := by
  obtain ⟨h1, h2, h3, h4, h6, -⟩ := hU
  have hW : (scC ν hν * C) • wModel lam Λ = scC ν hν • (C • wModel lam Λ) := mul_smul _ _ _
  have hn : ‖ν⁻¹‖ = 1 := by rw [norm_inv, hν1, inv_one]
  show IsIntP ((scC ν hν * C) • wModel lam Λ).a₁ ∧ IsIntP ((scC ν hν * C) • wModel lam Λ).a₂ ∧
    IsIntP ((scC ν hν * C) • wModel lam Λ).a₃ ∧ IsIntP ((scC ν hν * C) • wModel lam Λ).a₄ ∧
    IsIntP ((scC ν hν * C) • wModel lam Λ).a₆ ∧ ((scC ν hν * C) • wModel lam Λ).Δ = 1
  rw [hW]
  unfold IsIntP at h1 h2 h3 h4 h6 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scale_weierstrass_a1, norm_mul, hn, one_mul]; exact h1
  · rw [scale_weierstrass_a2, norm_mul, norm_pow, hn, one_pow, one_mul]; exact h2
  · rw [scale_weierstrass_a3, norm_mul, norm_pow, hn, one_pow, one_mul]; exact h3
  · rw [scale_weierstrass_a4, norm_mul, norm_pow, hn, one_pow, one_mul]; exact h4
  · rw [scale_weierstrass_a6, norm_mul, norm_pow, hn, one_pow, one_mul]; exact h6
  · rw [WeierstrassCurve.variableChange_Δ, scC_uinv, ← hν12, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hν)]
end GlobalTheory.CurveDictionary
