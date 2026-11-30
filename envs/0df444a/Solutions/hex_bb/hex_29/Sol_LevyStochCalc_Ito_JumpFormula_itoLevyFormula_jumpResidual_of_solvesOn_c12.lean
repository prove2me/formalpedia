-- Prove2me | solution 1 for LevyStochCalc.Ito.JumpFormula.itoLevyFormula_jumpResidual_of_solvesOn_c12
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:35:35.047843+00:00
-- url     : https://prove2.me/submissions/6ad5b53a-dea3-4a97-890b-5a1e8b76603b

import Definitions.hex_f3.hex_a6.Def_LevyStochCalc_Ito_ItoLevyBoundedDerivsSolutionIntegrandsC12_F000
import Definitions.hex_01.hex_49.Def_LevyStochCalc_Ito_ItoLevyBoundedDerivsSolutionMain_F000
import Theorems.hex_38.hex_39.Thm_LevyStochCalc_Ito_JumpFormula_ae_lintegral_compensatorDriftIntegrand_lt_top_c12
import Theorems.hex_fb.hex_56.Thm_LevyStochCalc_Ito_JumpFormula_itoLevyFormula_jumpResidual_of_boundedDerivs_c12
import Theorems.hex_ba.hex_3c.Thm_LevyStochCalc_Ito_JumpFormula_measurable_uncurry_cadlagRep
import Theorems.hex_b6.hex_6f.Thm_LevyStochCalc_Ito_JumpFormula_solvesOn_cadlagRep
import Theorems.hex_8c.hex_0f.Thm_LevyStochCalc_Ito_Picard_exists_globalSolution
import Theorems.hex_32.hex_7d.Thm_LevyStochCalc_Ito_Picard_lintegral_lintegral_sq_lt_top_of_supL2
import Theorems.hex_0f.hex_46.Thm_LevyStochCalc_Ito_Picard_lintegral_sq_mu_lt_top_of_energy
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace LevyStochCalc.Ito.JumpFormula
open LevyStochCalc.Ito.Setting LevyStochCalc.Ito.Picard LevyStochCalc.Ito.BigJump
  LevyStochCalc.Probability
universe u v
section Main
open LevyStochCalc.Brownian.Multidim
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {n d : ℕ}
  (W : LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion P d)
  (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
  (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (W.W j) ℱ)
  (hℱN : LevyStochCalc.Poisson.IsPoissonFiltration N ℱ)
  (coeffs : JumpDiffusionCoeffs n d E)
theorem _root_.solution [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ 0 ≤ ℱ t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hReg : coeffs.IsRegular ν) {L : ℝ} (hLip : coeffs.IsLipschitz ν L) (x₀ : Fin n → ℝ)
    (u : ℝ → (Fin n → ℝ) → ℝ) (hu : IsC12 u)
    {K₀ K₁ K₂ : ℝ} (hK₀ : ∀ s x, |timeDeriv u s x| ≤ K₀)
    (hK₁ : ∀ s x i, |gradient u s x i| ≤ K₁) (hK₂ : ∀ s x i j, |hessian u s x i j| ≤ K₂)
    (T : ℝ) (hT : 0 < T) :
    ∃ (X : JumpDiffusion W N coeffs x₀)
      (hsol : ∀ T' : ℝ, SolvesOn W N ℱ hℱW hℱN coeffs x₀ X.X T')
      (hXa : ∀ i : Fin n, ProgressivelyMeasurable ℱ fun ω s => X.X s ω i),
      (∀ (ω : Ω) (t : ℝ), Tendsto (fun s => X.X s ω) (𝓝[>] t) (𝓝 (X.X t ω))
          ∧ ∀ j : Fin n, ∃ L : ℝ, Tendsto (fun s => X.X s ω j) (𝓝[<] t) (𝓝 L))
      ∧ ∀ᵐ ω ∂P,
        (u T (X.X T ω) - u 0 (X.X 0 ω)
          - (∫ s in Set.Icc (0 : ℝ) T, driftIntegrand u coeffs s (X.X s ω))
          - MultidimBrownianMotion.stochasticIntegral W ℱ hℱW
              (fun s ω => diffusionIntegrand u coeffs.σ s (X.X s ω))
              (fun j => measurable_diffusionIntegrand_path_c12 hu hReg.2.1 X.measurable_path j)
              (fun j => progressivelyMeasurable_diffusionIntegrand_path_c12 hu hReg.2.1 hXa j)
              (fun j _ hT' => lintegral_sq_diffusionIntegrand_path_lt_top hK₁
                (hsol 0).h_σ_meas (hsol 0).h_σ_sq j hT') T ω)
          = LevyStochCalc.Poisson.Compensated.stochasticIntegral N ℱ hℱN
              (fun ω' s e => u s (X.X s ω' + coeffs.γ s (X.X s ω') e) - u s (X.X s ω'))
              (measurable_jumpIncrement_path_c12 hu hReg.2.2.1 X.measurable_path)
              (markedProgressivelyMeasurable_jumpIncrement_path_c12 hu hReg.2.2.1 hXa)
              (fun _ hT' => lintegral_sq_jumpIncrement_path_lt_top_c12 hu hK₁ (hsol 0).h_γ_meas
                (hsol 0).h_γ_sq hT') T ω
          + ∫ s in Set.Icc (0 : ℝ) T, ∫ e,
              compensatorDriftIntegrand u coeffs.γ s (X.X s ω) e ∂ν := by
  classical
  obtain ⟨X₀, hXm, hXa₀, hX0, hXcad, hXS, hXsol⟩ :=
    exists_globalSolution W N ℱ hℱW hℱN coeffs hℱ0 hnull hReg hLip x₀
  obtain ⟨G, hGm, hG0, hGp⟩ := exists_measurable_full_of_ae (P := P) hXcad
  have hG : MeasurableSet[ℱ 0] G := by
    simpa using (hnull Gᶜ hGm.compl hG0).compl
  have hXad : ∀ t : ℝ, Measurable[ℱ t] (X₀ t) := measurable_of_progressivelyMeasurable ℱ hXa₀
  set Y : ℝ → Ω → Fin n → ℝ := cadlagRep G X₀ with hYdef
  have hYm : Measurable (Function.uncurry Y) := measurable_uncurry_cadlagRep hGm hXm
  have hYa : ∀ i : Fin n, ProgressivelyMeasurable ℱ fun ω s => Y s ω i :=
    fun i => progressivelyMeasurable_cadlagRep hGp hG hXad i
  have hY0 : ∀ᵐ ω ∂P, Y 0 ω = x₀ := ae_cadlagRep_zero hG0 hX0
  have hYcad : ∀ (ω : Ω) (t : ℝ), Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω))
      ∧ ∀ i : Fin n, ∃ L : ℝ, Tendsto (fun s => Y s ω i) (𝓝[<] t) (𝓝 L) :=
    fun ω t => cadlagRep_cadlag hGp ω t
  have hYS : ∀ T' : ℝ, 0 < T' →
      ∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ) T', ∑ i, (‖Y (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2) ∂P < ⊤ :=
    fun T' hT' => by
      rw [hYdef, lintegral_iSup_cadlagRep hG0]
      exact hXS T' hT'
  have hYsol : ∀ T' : ℝ, SolvesOn W N ℱ hℱW hℱN coeffs x₀ Y T' := fun T' =>
    solvesOn_cadlagRep W N ℱ hℱW hℱN coeffs hGm hG0 hnull hReg.2.1 hReg.2.2.1 (hXsol 0).h_σ_sq
      (hXsol 0).h_γ_sq hXm hXa₀ hX0 hGp hXsol T'
  let X : JumpDiffusion W N coeffs x₀ :=
    jumpDiffusionOfSolvesOn W N ℱ hℱW hℱN coeffs x₀ hYm hY0
      (Eventually.of_forall fun ω t _ => hYcad ω t) hYS hYsol
  refine ⟨X, hYsol, hYa, hYcad, ?_⟩
  let S : SdeData X := SdeData.ofSolvesOn X ℱ hℱW hℱN hYa hYsol
  haveI : S.ℱ.IsRightContinuous := ‹ℱ.IsRightContinuous›
  have hrc : ℱ.rightCont = ℱ := Filtration.IsRightContinuous.eq
  have hℱ0' : ∀ t : ℝ, t ≤ 0 → S.ℱ.rightCont 0 ≤ S.ℱ.rightCont t := by
    intro t ht
    change ℱ.rightCont 0 ≤ ℱ.rightCont t
    rw [hrc]
    exact hℱ0 t ht
  have hYsq := fun b => lintegral_lintegral_sq_lt_top_of_supL2 hYS b
  have hμm : ∀ i : Fin n, Measurable (Function.uncurry fun ω s => coeffs.μ s (Y s ω) i) :=
    fun i => measurable_mu_comp_state coeffs hReg hYm i
  have hμp : ∀ i : Fin n, ProgressivelyMeasurable ℱ fun ω s => coeffs.μ s (Y s ω) i :=
    fun i => progressivelyMeasurable_comp_state hYa (f := fun s x => coeffs.μ s x i)
      ((measurable_pi_apply i).comp hReg.1)
  have hμq : ∀ (i : Fin n) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖coeffs.μ s (Y s ω) i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ :=
    fun i T' hT' => lintegral_sq_mu_lt_top_of_energy coeffs hReg hLip hYsq i hT'
  exact itoLevyFormula_jumpResidual_of_boundedDerivs_c12 W N coeffs x₀ X S hℱ0' hnull
    (fun t => measurable_of_progressivelyMeasurable ℱ hYa t) (fun ω t j => (hYcad ω t).2 j)
    hμm hμp hμq hReg.2.2.1 u hu hK₀ hK₁ hK₂ T hT (ae_integrableOn_drift_path hμm hμq T)
    (fun j => measurable_diffusionIntegrand_path_c12 hu hReg.2.1 X.measurable_path j)
    (fun j => progressivelyMeasurable_diffusionIntegrand_path_c12 hu hReg.2.1 hYa j)
    (fun j _ hT' => lintegral_sq_diffusionIntegrand_path_lt_top hK₁
      (hYsol 0).h_σ_meas (hYsol 0).h_σ_sq j hT')
    (measurable_jumpIncrement_path_c12 hu hReg.2.2.1 X.measurable_path)
    (markedProgressivelyMeasurable_jumpIncrement_path_c12 hu hReg.2.2.1 hYa)
    (fun _ hT' => lintegral_sq_jumpIncrement_path_lt_top_c12 hu hK₁ (hYsol 0).h_γ_meas
      (hYsol 0).h_γ_sq hT')
    (ae_lintegral_compensatorDriftIntegrand_lt_top_c12 hu hK₂ hReg.2.2.1 X.measurable_path
      (hYsol 0).h_γ_meas (hYsol 0).h_γ_sq hT)
end Main
end LevyStochCalc.Ito.JumpFormula
