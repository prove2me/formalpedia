-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_global_smooth_affine_verification_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:21:48.763686+00:00
-- url     : https://prove2.me/submissions/b6017a3c-8ca6-449f-aac0-70e3477964bf

import Theorems.hex_0a.hex_97.Thm_LoeffenRenaud2010_Bridges_actual_positive_horizon_affine_cash_bound
import Theorems.hex_64.hex_2a.Thm_LoeffenRenaud2010_Bridges_actual_affine_strategy_from_finite_horizon_bound
import Theorems.hex_9a.hex_c3.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_terminal_integrable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (w : ℝ → ℝ)
    (L : ℝ) (hL : 0 < L) (hC2 : ContDiff ℝ 2 w)
    (hN : ∀ x ≤ -L, w x = S+K*x)
    (hA : ∀ x, S+K*x ≤ w x)
    (hG : ∀ x ≥ (0 : ℝ), 1 ≤ deriv w x ∧
      X.GeneratorIntegrable w x ∧ X.generator w x ≤ q*w x) :
    ∀ x ≥ (0 : ℝ), ∀ A : ℝ≥0 → Ω → ℝ, LoeffenRenaud2010.admissible X x A →
      LoeffenRenaud2010.strategyValue X q x S K A ≤ (w x : EReal) := by
  intro x hx D hD
  have hZ := LoeffenRenaud2010.Bridges.actual_finite_mean_terminal_integrable X q x S K hq hx hm D hD
  exact LoeffenRenaud2010.Bridges.actual_affine_strategy_from_finite_horizon_bound
    X q x S K hq hx D hD.1 (w x) hZ
      (fun n => by
        have h := LoeffenRenaud2010.Bridges.actual_positive_horizon_affine_cash_bound
          X hX hcomplete q hq S K hK hK1 hm w L hL hC2 hN hA hG x hx D hD
          ((n+1 : ℕ) : ℝ≥0) (by positivity)
        simpa only [ENNReal.coe_natCast,NNReal.coe_natCast] using h)
