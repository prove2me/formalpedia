-- Prove2me | solution 1 for You2015.Asymp.as_conv_of_h_infinity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:16:48.663392+00:00
-- url     : https://prove2.me/submissions/14afe916-09cd-4db1-bc3c-39b6cf0abceb

import Definitions.hex_28.hex_49.Def_You2015_Asymp_Lib_AS

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open You2015.Asymp

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (τ : ℝ≥0) (hτ : 0 < τ) (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x)
    (hinf : ∫⁻ s in Set.Ici (0 : ℝ), ∫⁻ ω, ‖x s.toNNReal ω‖ₑ ^ 2 ∂P < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => x t ω) atTop (𝓝 0) := by
  obtain ⟨J, hJ⟩ := You2015.Asymp.Lib.isSol_of_solves hx
  exact You2015.Asymp.Lib.as_of_hinf h21 h22 hτ hτK₃ hJ hinf
