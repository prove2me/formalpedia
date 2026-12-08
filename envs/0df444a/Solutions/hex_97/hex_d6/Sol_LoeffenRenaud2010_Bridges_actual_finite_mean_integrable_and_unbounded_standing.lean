-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_mean_integrable_and_unbounded_standing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:00:53.076052+00:00
-- url     : https://prove2.me/submissions/fd0ceb84-b4ab-43ff-82d9-8d27decb8340

import Theorems.hex_ec.hex_e3.Thm_LoeffenRenaud2010_Bridges_finite_mean_of_right_exponential_slope
import Theorems.hex_81.hex_31.Thm_LoeffenRenaud2010_Bridges_finite_mean_avram_psi_right_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    Integrable (X.X 1) P ∧
      (¬ X.HasMonotonePaths → ¬ X.BoundedVariation → X.Standing) := by
  letI : IsProbabilityMeasure P := X.isProbability
  have hz : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hψ := LoeffenRenaud2010.Bridges.finite_mean_avram_psi_right_derivative X hmean
  have hD : HasDerivWithinAt (fun t => Real.exp (X.ψ t)) (LoeffenRenaud2010.meanRate X) (Ici 0) 0 := by
    simpa [hz] using hψ.exp
  have hf : 𝓝[Ici (0 : ℝ) \ {0}] 0 = 𝓝[>] (0 : ℝ) := by
    congr 1
    ext x
    simp [lt_iff_le_and_ne,ne_comm]
  have H := (hasDerivWithinAt_iff_tendsto_slope.1 hD)
  rw [hf] at H
  change Tendsto (fun t => slope (fun u => Real.exp (X.ψ u)) 0 t) (𝓝[>] (0 : ℝ))
    (𝓝 (LoeffenRenaud2010.meanRate X)) at H
  simp only [slope_def_field,sub_zero,hz,Real.exp_zero] at H
  have hI : Integrable (X.X 1) P := by
    refine LoeffenRenaud2010.Bridges.finite_mean_of_right_exponential_slope P (X.X 1)
      ((X.adapted 1).mono (𝓕.le 1) le_rfl) (fun t ht _ => (X.laplace 1 t ht.le).1)
      (LoeffenRenaud2010.meanRate X) ?_
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hh := (X.laplace 1 t (mem_Ioi.mp ht).le).2
    simp [hh,measureReal_def,SpectrallyNegativeLevy.ψ]
  refine ⟨hI,fun hX hBV => ⟨hX,hI,?_⟩⟩
  by_cases h : 0 < X.σ
  · exact Or.inl h
  · have hσ : X.σ = 0 := le_antisymm (le_of_not_gt h) X.σ_nonneg
    exact Or.inr (Or.inl (not_lt_top_iff.mp (fun hfin => hBV ⟨hσ,hfin⟩)))
