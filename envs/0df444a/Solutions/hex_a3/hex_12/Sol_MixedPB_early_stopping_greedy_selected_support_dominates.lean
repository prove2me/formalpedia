-- Prove2me | solution 1 for MixedPB.early_stopping_greedy_selected_support_dominates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:55:38.049818+00:00
-- url     : https://prove2.me/submissions/226aa20b-fc9f-47c3-af35-d6bcaadfc1b2

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace ESSupp

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma run_mono (I : Instance n P) (B : ℝ) (v : GreedyVariant) (S T : Finset P)
    (h : GreedyRun I B v S T) : S ⊆ T := by
  induction h with
  | stop _ _ => exact subset_rfl
  | stop_early _ _ _ _ _ => exact subset_rfl
  | step_standard S T p _ _ _ ih => exact (Finset.subset_insert p S).trans ih
  | step_early S T p _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

end ESSupp

open ESSupp in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ E : Finset P)
    (h : IsGreedyOutcome I .earlyStopping B P₀ E) :
    P₀ ⊆ E ∧ ∀ p ∈ E \ P₀, ∀ q, q ∉ E → (supporters I q).card ≤ (supporters I p).card := by
  unfold IsGreedyOutcome at h
  refine ⟨run_mono I B _ _ _ h, ?_⟩
  induction h with
  | stop _ _ => intro p hp; simp at hp
  | stop_early _ _ _ _ _ => intro p hp; simp at hp
  | step_standard _ _ _ hv _ _ _ => cases hv
  | step_early S T p0 _ hmax _ hrest ih =>
      intro p hp q hq
      have hsub := run_mono I B _ _ _ hrest
      rw [Finset.mem_sdiff] at hp
      by_cases hpp : p = p0
      · subst hpp
        exact hmax.2 q (fun hqS => hq (hsub (Finset.mem_insert_of_mem hqS)))
      · exact ih p (Finset.mem_sdiff.mpr ⟨hp.1, by simp [hpp, hp.2]⟩) q hq
