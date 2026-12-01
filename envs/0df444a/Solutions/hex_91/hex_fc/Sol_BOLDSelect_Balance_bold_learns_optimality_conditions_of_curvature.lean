-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_optimality_conditions_of_curvature
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:44:36.213193+00:00
-- url     : https://prove2.me/submissions/50e10a39-fd0b-4e2f-8318-896b611d0003

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_3f.hex_69.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_of_regular_strict
import Theorems.hex_18.hex_b1.Thm_BOLDSelect_Balance_regular_of_curvature
import Theorems.hex_27.hex_3c.Thm_BOLDSelect_Balance_strictMono_rateD_of_curvature

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hC : ∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) ∧
      ∀ q ∈ Θ x, ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q))
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => balanceSum Fam
        (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1) := by
  have hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ| := by
    intro x
    obtain ⟨D2, hD2, hcont⟩ := hC x
    exact regular_of_curvature Fam hFam μ Θ a b hΘ x D2 (fun θ _ u hu => (hD2 θ u hu).1) hcont
      (fun q hq => (hD2 q q (hΘ.2.2 x x q hq q hq q (by simp))).2)
  have hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q := by
    intro z q _ u v hu hv huv
    obtain ⟨D2, hD2, -⟩ := hC z
    exact strictMono_rateD_of_curvature Fam hFam z D2 hD2 q u v hu hv huv
  exact bold_learns_optimality_conditions_of_regular_strict hM P Fam hFam μ hμ xstar hxstar a b hH
    Θ hΘ hA1 hA2 hA3 hReg hS W hW θ0 hθ0 X hX
