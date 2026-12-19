-- Prove2me | solution 1 for MixedPB.mixing_greedy_with_itself_at_extreme_shares
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:34:36.248461+00:00
-- url     : https://prove2.me/submissions/758ff88e-29bb-41cc-8ae3-b6f758ce9675

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace GEnds

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma run_from_exhaustive (I : Instance n P) (B : ℝ) (v : GreedyVariant) (S T : Finset P)
    (h : GreedyRun I B v S T) (hS : ExhaustiveAt I B S) : T = S := by
  cases h with
  | stop _ _ => rfl
  | stop_early _ _ _ _ _ => rfl
  | step_standard _ _ p _ hmax _ =>
      exact absurd hmax.1.2 (not_le.mpr (hS p hmax.1.1))
  | step_early _ _ p _ hmax haff _ =>
      exact absurd haff (not_le.mpr (hS p hmax.1))

lemma standard_run_exhaustive (I : Instance n P) (B : ℝ) (S T : Finset P)
    (h : GreedyRun I B .standard S T) : ExhaustiveAt I B T := by
  induction h with
  | stop _ hstop => exact hstop
  | stop_early _ _ hv _ _ => cases hv
  | step_standard _ _ _ _ _ _ ih => exact ih
  | step_early _ _ _ hv _ _ _ _ => cases hv

end GEnds

open GEnds in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) :
    (∀ P₀ Q : Finset P, (∃ T, IsGreedyOutcome I .standard B P₀ T ∧
        IsGreedyOutcome I .standard B T Q) ↔ IsGreedyOutcome I .standard B P₀ Q) ∧
    (∀ Q : Finset P, (∃ T, IsGreedyOutcome I .standard 0 ∅ T ∧
        IsGreedyOutcome I .standard B T Q) ↔ IsGreedyOutcome I .standard B ∅ Q) := by
  unfold IsGreedyOutcome
  refine ⟨fun P₀ Q => ⟨?_, fun h => ⟨Q, h, GreedyRun.stop Q (standard_run_exhaustive I B _ _ h)⟩⟩,
    fun Q => ⟨?_, fun h => ⟨∅, GreedyRun.stop ∅ ?_, h⟩⟩⟩
  · rintro ⟨T, h1, h2⟩
    have := run_from_exhaustive I B _ T Q h2 (standard_run_exhaustive I B _ _ h1)
    rwa [this]
  · rintro ⟨T, h1, h2⟩
    have hex : ExhaustiveAt I 0 ∅ := fun p _ => by simpa [costSet] using I.cost_pos p
    have := run_from_exhaustive I 0 _ ∅ T h1 hex
    rwa [this] at h2
  · exact fun p _ => by simpa [costSet] using I.cost_pos p
