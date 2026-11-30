-- Prove2me | solution 1 for ScenarioApproach.Removal.violation_tail_le_removal_bound_two_dim
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:24:32.841535+00:00
-- url     : https://prove2.me/submissions/b6873a33-e39e-4d2e-9fc4-a6aa48d19c55

import Mathlib
import Definitions.hex_a0.hex_93.Def_ScenarioApproach_Generalization_violation
import Definitions.hex_b2.hex_f7.Def_ScenarioApproach_Removal_scenarioProgram
import Theorems.hex_72.hex_58.Thm_ScenarioApproach_Removal_violation_tail_le_removal_bound

open MeasureTheory
open ScenarioApproach.Removal

theorem solution {N k : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P]
    (Θ : Set (EuclideanSpace ℝ (Fin 2))) (Θδ : Δ → Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2))
    (hconv : ConvexClosedConstraints Θ Θδ)
    (hexu : ExistsUniqueSolution Θ Θδ c)
    (hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × Δ | p.1 ∈ Θδ p.2})
    (hsol_meas : ∀ (m : ℕ) (θs : (Fin m → Δ) → EuclideanSpace ℝ (Fin 2)),
      (∀ ω, IsSolution Θ Θδ c ω (θs ω)) → Measurable θs)
    (hN : 2 ≤ N) (hkN : k ≤ N)
    (I : (Fin N → Δ) → Finset (Fin N)) (hIcard : ∀ ω, (I ω).card = k)
    (θk : (Fin N → Δ) → EuclideanSpace ℝ (Fin 2))
    (hθk : ∀ ω, IsSolutionWithout Θ Θδ c ω (I ω) (θk ω))
    (hviol : ∀ᵐ ω ∂(Measure.pi (fun _ : Fin N => P)), ∀ i ∈ I ω, θk ω ∉ Θδ (ω i))
    (hθk_meas : Measurable θk)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Measure.pi (fun _ : Fin N => P) {ω | ε < ScenarioApproach.Generalization.violation P Θδ (θk ω)} ≤
      ENNReal.ofReal (((k + 1).choose k : ℝ) *
        ∑ i ∈ Finset.range (k + 2), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)) := by
  have h := violation_tail_le_removal_bound P Θ Θδ c hconv hexu hmeas hsol_meas (by norm_num) hN
    hkN I hIcard θk hθk hviol hθk_meas ε hε0 hε1
  simpa using h
