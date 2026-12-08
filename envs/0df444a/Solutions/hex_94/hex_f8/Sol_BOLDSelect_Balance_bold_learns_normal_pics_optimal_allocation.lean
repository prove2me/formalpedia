-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_normal_pics_optimal_allocation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:46:35.401234+00:00
-- url     : https://prove2.me/submissions/8ca3a158-6b12-466c-b157-5756b29230cd

import Theorems.hex_f2.hex_ef.Thm_BOLDSelect_Balance_bold_learns_normal_optimal_allocation
import Theorems.hex_89.hex_ec.Thm_BOLDSelect_Balance_normal_pics_rate_of_tendsto
import Theorems.hex_e7.hex_d8.Thm_BOLDSelect_Balance_normal_balance_conditions_optimal

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (μ xstar - μ x) ^ 2 / (2 * ((s xstar : ℝ) / γ xstar + (s x : ℝ) / γ x))
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → E β ≤ E α) ∧
      (∀ N : Fin M → ℕ → ℕ, (∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x))) →
        Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
          (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n <
            (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop (𝓝 (E α))) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by
  intro E
  obtain ⟨α, hα, hα1, h7, h8, hae⟩ :=
    bold_learns_normal_optimal_allocation hM P Fam s hs hFam μ hμ xstar hxstar W hW θ0 X hX
  have hne : ∃ x, x ≠ xstar := by
    by_cases h : xstar = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [h]; intro h'; simp [Fin.ext_iff] at h'
    · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
  refine ⟨α, hα, hα1, fun β hβ hβ1 => ?_,
    fun N hN => normal_pics_rate_of_tendsto P Fam s hs hFam μ xstar hxstar hne W hW N α hα hN, hae⟩
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  refine le_ciInf fun x => ?_
  obtain ⟨y, hy, hle⟩ := normal_balance_conditions_optimal μ (fun z => (s z : ℝ)) α xstar
    (fun z => by have := hs z; positivity) hxstar hα hα1 h7 h8 β hβ hβ1 x.1 x.2
  refine (ciInf_le (Finite.bddBelow_range _) ⟨y, hy⟩).trans ?_
  have e1 : (μ xstar - μ y) ^ 2 = (μ y - μ xstar) ^ 2 := by ring
  have e2 : (μ xstar - μ x.1) ^ 2 = (μ x.1 - μ xstar) ^ 2 := by ring
  simp only [e1, e2]
  exact hle


