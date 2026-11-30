-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:48:30.712568+00:00
-- url     : https://prove2.me/submissions/9c348263-9cb9-4233-aca3-2adcfc9ce34a

import Theorems.hex_b9.hex_02.Thm_TFIMPhaseDiagram_Classical_theorem_11_classical
import Theorems.hex_ed.hex_3b.Thm_TFIMPhaseDiagram_Classical_theorem_11_trotter

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

open TFIMPhaseDiagram.Classical in
theorem solution :
  ∃ (P : RAMProgram) (C d : ℕ), Admissible P ∧ 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ (h η : Fin n → ℝ), spectralWidth J * alpha (minField η) ≤ 1 →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ q : Query n, SuccessfulRun P (goalBudget C d J h η ε δ) J h η ε δ q := by
  obtain ⟨P, C, d, hP, hC, hX⟩ := theorem_11_classical
  refine ⟨P, C, d, hP, hC, ?_⟩
  intro n hn J hJ h η hsw ε δ hε0 hε1 hδ0 hδ1 q
  obtain ⟨M, hM, h9, h10, hh, hmeas, hprob⟩ := hX n hn J hJ h η hsw ε δ hε0 hε1 hδ0 hδ1 q
  refine ⟨hh, hmeas, hprob.trans (measureReal_mono (fun ω hω =>
    theorem_11_trotter hn J hJ h η ε ⟨hε0, hε1⟩ M hM h9 h10 q _ hω) ?_)⟩
  exact measure_ne_top _ _
