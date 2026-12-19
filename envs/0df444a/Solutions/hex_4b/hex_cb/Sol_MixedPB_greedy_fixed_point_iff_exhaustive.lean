-- Prove2me | solution 1 for MixedPB.greedy_fixed_point_iff_exhaustive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:13:16.598877+00:00
-- url     : https://prove2.me/submissions/2ce81bcd-4a39-447a-8e7d-84f8ec9ec8d1

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P) :
    (IsGreedyOutcome I .standard B_G P₀ P₀ ↔ ExhaustiveAt I B_G P₀) ∧
    (ExhaustiveAt I B_G P₀ → ∀ v T, IsGreedyOutcome I v B_G P₀ T → T = P₀) := by
  classical
  have mono : ∀ v S T, GreedyRun I B_G v S T → S ⊆ T := by
    intro v S T h
    induction h with
    | stop _ _ => exact subset_rfl
    | stop_early _ _ _ _ _ => exact subset_rfl
    | step_standard S T p _ _ _ ih => exact (Finset.subset_insert p S).trans ih
    | step_early S T p _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih
  refine ⟨⟨fun h => ?_, fun h => GreedyRun.stop P₀ h⟩, fun hex v T h => ?_⟩
  · unfold IsGreedyOutcome at h
    cases h with
    | stop _ hstop => exact hstop
    | stop_early _ _ hv _ _ => exact absurd hv (by decide)
    | step_standard _ _ p _ hmax hrest =>
      exact absurd (mono _ _ _ hrest (Finset.mem_insert_self p P₀)) hmax.1.1
    | step_early _ _ _ hv _ _ _ => exact absurd hv (by decide)
  · unfold IsGreedyOutcome at h
    cases h with
    | stop _ _ => rfl
    | stop_early _ _ _ _ _ => rfl
    | step_standard _ _ p _ hmax _ =>
      have := hex p hmax.1.1
      linarith [hmax.1.2]
    | step_early _ _ p _ hmax haff _ =>
      have := hex p hmax.1
      linarith
