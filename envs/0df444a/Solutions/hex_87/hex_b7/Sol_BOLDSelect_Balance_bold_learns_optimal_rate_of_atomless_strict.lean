-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_optimal_rate_of_atomless_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:13:37.720544+00:00
-- url     : https://prove2.me/submissions/739116d4-bb57-41c3-a18f-6d42b0b48cf7

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_0a.hex_14.Thm_BOLDSelect_Balance_bold_learns_optimal_allocation_of_atomless_strict
import Theorems.hex_66.hex_b6.Thm_BOLDSelect_Balance_bold_ties_finitely_often_of_atomless
import Theorems.hex_a9.hex_16.Thm_BOLDSelect_Balance_gammaRate_div_tendsto
import Theorems.hex_61.hex_d8.Thm_BOLDSelect_Balance_general_optimal_individual_balance

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hatom : ∀ x c, Fam x (μ x) {c} = 0)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (hθ0' : ∀ x y, x ≠ y → θ0 y ≠ μ x)
    (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      ∀ᵐ ω ∂P, ∀ x, x ≠ xstar →
        Tendsto (fun n => gammaRate Fam (sampleCount (fun m => X m ω) n)
            (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar x / n) atTop
          (𝓝 (⨅ y ∈ univ.erase xstar, ⨅ v ∈ Icc (μ y) (μ xstar),
            ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
              ENNReal.ofReal (α y) * rateE Fam y v (μ y))) := by
  obtain ⟨α, hα, hα1, hopt, hconv⟩ := bold_learns_optimal_allocation_of_atomless_strict hM P Fam
    hFam μ hμ xstar hxstar a b hH Θ hΘ hA1 hA2 hA3 hatom hS W hW θ0 hθ0 hθ0' X hX
  have hθ := bold_ties_finitely_often_of_atomless hM P Fam hFam μ hμ xstar hxstar a b hH Θ hΘ hA1 hA2 hA3
    hatom W hW θ0 hθ0 hθ0' X hX
  have h6 := general_optimal_individual_balance Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH α hα
    hα1 hopt
  refine ⟨α, hα, hα1, hopt, ?_⟩
  filter_upwards [hconv, hθ] with ω h1 h2 x hx
  have heq : (⨅ y ∈ univ.erase xstar, ⨅ v ∈ Icc (μ y) (μ xstar),
      ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α y) * rateE Fam y v (μ y)) =
      ⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x) :=
    le_antisymm (iInf₂_le x (Finset.mem_erase.2 ⟨hx, mem_univ _⟩))
      (le_iInf₂ fun y hy => (h6 x y hx (Finset.ne_of_mem_erase hy)).le)
  rw [heq]
  exact gammaRate_div_tendsto Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH hS
    (fun n => sampleCount (fun m => X m ω) n)
    (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) α hα h1 h2.1 x hx


