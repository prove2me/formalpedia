-- Prove2me | solution 1 for MixedPB.value_greedy_depends_only_on_value_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:13:25.05101+00:00
-- url     : https://prove2.me/submissions/99bbeff9-3d3f-4b47-8f24-9895af16ecbd

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

open MixedPB

namespace VGOrd

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma run_transfer (I : Instance n P) (μ μ' : P → ℝ) (B : ℝ)
    (h : ∀ p q, projectValue I μ q ≤ projectValue I μ p →
      projectValue I μ' q ≤ projectValue I μ' p)
    (S T : Finset P) (hr : ValueGreedyRun I μ B S T) : ValueGreedyRun I μ' B S T := by
  induction hr with
  | stop S hstop => exact ValueGreedyRun.stop S hstop
  | step S T p haff hmax _ ih =>
      exact ValueGreedyRun.step S T p haff (fun q hq => h p q (hmax q hq)) ih

end VGOrd

open VGOrd in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ Pstar : Finset P) :
    (∀ μ μ' : P → ℝ,
      (∀ p q, projectValue I μ q ≤ projectValue I μ p ↔
        projectValue I μ' q ≤ projectValue I μ' p) →
      (IsValueGreedyOutcome I μ B P₀ Pstar ↔ IsValueGreedyOutcome I μ' B P₀ Pstar)) ∧
    (∀ (μ : P → ℝ) (k : ℝ), 0 < k →
      (IsValueGreedyOutcome I (fun p => k * μ p) B P₀ Pstar ↔
        IsValueGreedyOutcome I μ B P₀ Pstar)) := by
  have key : ∀ μ μ' : P → ℝ,
      (∀ p q, projectValue I μ q ≤ projectValue I μ p ↔
        projectValue I μ' q ≤ projectValue I μ' p) →
      (IsValueGreedyOutcome I μ B P₀ Pstar ↔ IsValueGreedyOutcome I μ' B P₀ Pstar) := by
    intro μ μ' h
    unfold IsValueGreedyOutcome
    exact ⟨run_transfer I μ μ' B (fun p q => (h p q).1) P₀ Pstar,
      run_transfer I μ' μ B (fun p q => (h p q).2) P₀ Pstar⟩
  refine ⟨key, fun μ k hk => key _ _ fun p q => ?_⟩
  have hv : ∀ r, projectValue I (fun p => k * μ p) r = k * projectValue I μ r := by
    intro r
    unfold projectValue
    ring
  rw [hv, hv]
  exact mul_le_mul_iff_of_pos_left hk
