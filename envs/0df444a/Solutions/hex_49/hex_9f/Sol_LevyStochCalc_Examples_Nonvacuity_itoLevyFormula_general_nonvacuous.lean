-- Prove2me | solution 1 for LevyStochCalc.Examples.Nonvacuity.itoLevyFormula_general_nonvacuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:36:05.840137+00:00
-- url     : https://prove2.me/submissions/5eb462b4-464c-4abb-834c-e73dd8336930

import Definitions.hex_d5.hex_93.Def_LevyStochCalc_Brownian_AugmentedFiltration_F000
import Definitions.hex_30.hex_e2.Def_LevyStochCalc_Brownian_AugmentedFiltration_F001
import Definitions.hex_5b.hex_d0.Def_LevyStochCalc_Brownian_Filtered_F000
import Definitions.hex_f8.hex_80.Def_LevyStochCalc_Brownian_MultidimIto_F000
import Definitions.hex_af.hex_b1.Def_LevyStochCalc_Driver_Existence_F000
import Definitions.hex_70.hex_1e.Def_LevyStochCalc_Driver_Joint_F000
import Definitions.hex_cd.hex_1d.Def_LevyStochCalc_Ito_ItoLevyBoundedDerivsSolutionIntegrands_F000
import Definitions.hex_89.hex_e8.Def_LevyStochCalc_Ito_PicardWellPosed_F000
import Definitions.hex_f4.hex_86.Def_LevyStochCalc_Ito_SdeDataOfSolvesOn_F000
import Definitions.hex_c6.hex_4d.Def_LevyStochCalc_Poisson_Compensated_F000
import Definitions.hex_79.hex_75.Def_LevyStochCalc_Poisson_Filtered_F000
import Definitions.hex_14.hex_97.Def_LevyStochCalc_Poisson_PredictableRepresentation_F001
import Definitions.hex_12.hex_8c.Def_NonvacuityItoLevy_F001
import Theorems.hex_36.hex_44.Thm_LevyStochCalc_Brownian_IsBrownianFiltration_rightCont
import Theorems.hex_2a.hex_58.Thm_LevyStochCalc_Driver_LevyDriver_isPoissonFiltration
import Theorems.hex_a4.hex_b1.Thm_LevyStochCalc_Examples_Nonvacuity_coeffs_isRegular
import Theorems.hex_7b.hex_0a.Thm_LevyStochCalc_Ito_JumpFormula_itoLevyFormula_general
import Theorems.hex_8c.hex_0f.Thm_LevyStochCalc_Ito_Picard_exists_globalSolution
import Theorems.hex_30.hex_f0.Thm_LevyStochCalc_Poisson_IsPoissonFiltration_rightCont
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace LevyStochCalc.Examples.Nonvacuity
open LevyStochCalc.Ito.Setting LevyStochCalc.Ito.JumpFormula
open LevyStochCalc.Brownian.Multidim (MultidimBrownianMotion)
open LevyStochCalc.Poisson (PoissonRandomMeasure)
open LevyStochCalc.Ito.BigJump (SdeData)
theorem _root_.solution :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : MultidimBrownianMotion P 1) (N : PoissonRandomMeasure P jumpIntensity)
      (X : JumpDiffusion W N coeffs (0 : Fin 1 → ℝ)) (S : SdeData X)
      (_ : S.ℱ.IsRightContinuous)
      (_hℱ0 : ∀ t : ℝ, t ≤ 0 → S.ℱ 0 ≤ S.ℱ t)
      (_hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[S.ℱ 0] s)
      (_hμmeas : Measurable (Function.uncurry coeffs.μ))
      (hσmeas : Measurable (Function.uncurry coeffs.σ))
      (hγmeas : Measurable fun q : ℝ × (Fin 1 → ℝ) × ℝ => coeffs.γ q.1 q.2.1 q.2.2)
      (_hμq : ∀ (i : Fin 1) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
        (‖coeffs.μ s (X.X s ω) i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
      (hu : ContDiff ℝ 2 (Function.uncurry uSq))
      (_hT : (0 : ℝ) < 1)
      (h_sigmaGrad_sq : ∀ j : Fin 1, ∀ T' : ℝ, 0 < T' →
        ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
          (‖diffusionIntegrand uSq coeffs.σ s (X.X s ω) j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
      (h_jumpInt_sq : ∀ T' : ℝ, 0 < T' →
        ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', ∫⁻ e,
          (‖uSq s (X.X s ω + coeffs.γ s (X.X s ω) e) - uSq s (X.X s ω)‖₊ : ℝ≥0∞) ^ 2
            ∂jumpIntensity ∂volume ∂P < ⊤)
      (_h_compDrift_int : ∀ᵐ ω ∂P, ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ e,
        (‖compensatorDriftIntegrand uSq coeffs.γ s (X.X s ω) e‖₊ : ℝ≥0∞)
          ∂jumpIntensity ∂volume < ⊤),
      ∀ᵐ ω ∂P,
        uSq 1 (X.X 1 ω) - uSq 0 (X.X 0 ω)
          = (∫ s in Set.Icc (0 : ℝ) 1, driftIntegrand uSq coeffs s (X.X s ω))
            + MultidimBrownianMotion.stochasticIntegral W S.ℱ S.isBrownian
                (fun s ω => diffusionIntegrand uSq coeffs.σ s (X.X s ω))
                (fun j => measurable_diffusionIntegrand_path hu hσmeas X.measurable_path j)
                (fun j => progressivelyMeasurable_diffusionIntegrand_path hu hσmeas S.X_prog j)
                h_sigmaGrad_sq 1 ω
            + LevyStochCalc.Poisson.Compensated.stochasticIntegral N S.ℱ S.isPoisson
                (fun ω' s e => uSq s (X.X s ω' + coeffs.γ s (X.X s ω') e) - uSq s (X.X s ω'))
                (measurable_jumpIncrement_path hu hγmeas X.measurable_path)
                (markedProgressivelyMeasurable_jumpIncrement_path hu hγmeas S.X_prog)
                h_jumpInt_sq 1 ω
            + ∫ s in Set.Icc (0 : ℝ) 1, ∫ e,
                compensatorDriftIntegrand uSq coeffs.γ s (X.X s ω) e ∂jumpIntensity := by
  classical
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyStochCalc.Driver.LevyDriver.exists 1 ℝ jumpIntensity
  set ℱ : Filtration ℝ ‹MeasurableSpace Ω› :=
    LevyStochCalc.Brownian.augFiltration D.filtration.rightCont P with hFdef
  haveI hFrc : ℱ.IsRightContinuous := by
    rw [hFdef]
    exact LevyStochCalc.Brownian.isRightContinuous_augFiltration D.filtration P
  have hℱW : ∀ j : Fin 1, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ := fun j => by
    rw [hFdef]
    exact LevyStochCalc.Brownian.isBrownianFiltration_augFiltration
      (D.isBrownianFiltration j).rightCont
  have hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ := by
    rw [hFdef]
    exact LevyStochCalc.Poisson.isPoissonFiltration_augFiltration D.isPoissonFiltration.rightCont
  have hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ 0 ≤ ℱ t := fun t ht =>
    le_of_eq (LevyStochCalc.Brownian.augFiltration_of_nonpos D.filtration.rightCont P ht).symm
  have hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s :=
    fun s hs h0 =>
      LevyStochCalc.Brownian.measurableSet_augFiltration_of_null D.filtration.rightCont P hs h0
  obtain ⟨Xp, hXm, hXa, hX0, hXcad, hXS, hXsol⟩ :=
    LevyStochCalc.Ito.Picard.exists_globalSolution D.W D.N ℱ hℱW hℱN coeffs hℱ0 hnull
      coeffs_isRegular coeffs_isLipschitz (0 : Fin 1 → ℝ)
  let X : JumpDiffusion D.W D.N coeffs (0 : Fin 1 → ℝ) :=
    LevyStochCalc.Ito.Picard.jumpDiffusionOfSolvesOn D.W D.N ℱ hℱW hℱN coeffs 0 hXm hX0 hXcad
      hXS hXsol
  let S : SdeData X := SdeData.ofSolvesOn X ℱ hℱW hℱN hXa hXsol
  haveI hSrc : S.ℱ.IsRightContinuous := hFrc
  have hμq : ∀ (i : Fin 1) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖coeffs.μ s (X.X s ω) i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
    intro i T' _
    simp [coeffs]
  have h_sigmaGrad_sq : ∀ j : Fin 1, ∀ T' : ℝ, 0 < T' →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
        (‖diffusionIntegrand uSq coeffs.σ s (X.X s ω) j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
    intro j T' _
    simp_rw [diffusionIntegrand_uSq]
    exact lintegral_sq_comp_lt_top X.sup_L2 (fun y => 2 * y) 4 0 nnnorm_two_mul_sq_le T'
  have h_jumpInt_sq : ∀ T' : ℝ, 0 < T' →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', ∫⁻ e,
        (‖uSq s (X.X s ω + coeffs.γ s (X.X s ω) e) - uSq s (X.X s ω)‖₊ : ℝ≥0∞) ^ 2
          ∂jumpIntensity ∂volume ∂P < ⊤ := by
    intro T' _
    have hrw : ∀ (s : ℝ) (ω : Ω), ∫⁻ e,
        (‖uSq s (X.X s ω + coeffs.γ s (X.X s ω) e) - uSq s (X.X s ω)‖₊ : ℝ≥0∞) ^ 2
          ∂jumpIntensity = (‖2 * X.X s ω 0 + 1‖₊ : ℝ≥0∞) ^ 2 := by
      intro s ω
      simp only [jumpIntensity]
      rw [lintegral_dirac]
      rw [jumpIncrement_uSq]
      norm_num
    simp_rw [hrw]
    exact lintegral_sq_comp_lt_top X.sup_L2 (fun y => 2 * y + 1) 8 2
      nnnorm_two_mul_add_one_sq_le T'
  have h_compDrift_int : ∀ᵐ ω ∂P, ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ e,
      (‖compensatorDriftIntegrand uSq coeffs.γ s (X.X s ω) e‖₊ : ℝ≥0∞)
        ∂jumpIntensity ∂volume < ⊤ := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have hrw : ∀ s : ℝ, ∫⁻ e,
        (‖compensatorDriftIntegrand uSq coeffs.γ s (X.X s ω) e‖₊ : ℝ≥0∞) ∂jumpIntensity = 1 := by
      intro s
      simp only [jumpIntensity, compensatorDriftIntegrand_uSq]
      rw [lintegral_dirac]
      norm_num
    simp_rw [hrw]
    rw [setLIntegral_one, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hmain := itoLevyFormula_general (W := D.W) (N := D.N) (coeffs := coeffs)
    (0 : Fin 1 → ℝ) X S hℱ0 hnull measurable_uncurry_mu measurable_uncurry_sigma
    measurable_gamma hμq uSq contDiff_uSq 1 one_pos h_sigmaGrad_sq h_jumpInt_sq h_compDrift_int
  exact ⟨Ω, inferInstance, P, inferInstance, D.W, D.N, X, S, hSrc, hℱ0, hnull,
    measurable_uncurry_mu, measurable_uncurry_sigma, measurable_gamma, hμq, contDiff_uSq,
    one_pos, h_sigmaGrad_sq, h_jumpInt_sq, h_compDrift_int, hmain⟩
end LevyStochCalc.Examples.Nonvacuity
