-- Prove2me | solution 1 for BOLDSelect.Balance.bold_gamma_expected_allocation_tendsto_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:08:11.185294+00:00
-- url     : https://prove2.me/submissions/46ebb215-68bc-4417-9591-52320c729f2e

import Theorems.hex_aa.hex_dd.Thm_BOLDSelect_Balance_expected_proportion_tendsto_of_ae
import Theorems.hex_f2.hex_bc.Thm_BOLDSelect_Balance_bold_learns_gamma_optimal_allocation

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      ∀ x : Fin M,
        Tendsto (fun n => ∫ ω, (sampleCount (fun m => X m ω) n x : ℝ) / n ∂P) atTop
          (𝓝 (α x)) := by
  obtain ⟨α, h1, h2, h3, h4⟩ := bold_learns_gamma_optimal_allocation hM P Fam k hk hFam μ hμ hμpos xstar hxstar W hW θ0 hθ0 X hX
  exact ⟨α, h1, h2, h3, fun x => expected_proportion_tendsto_of_ae P X hXm α h4 x⟩
