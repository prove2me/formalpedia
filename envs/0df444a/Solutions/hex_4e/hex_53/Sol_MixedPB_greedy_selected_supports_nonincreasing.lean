-- Prove2me | solution 1 for MixedPB.greedy_selected_supports_nonincreasing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:24:35.699348+00:00
-- url     : https://prove2.me/submissions/70422308-6778-45c9-ac22-db0fb2fef269

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB
namespace GreedySupportMono

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Every project added by a standard Greedy run was affordable at the run's start. -/
lemma added_affordable (I : Instance n P) (B : ℝ) {S T : Finset P}
    (h : GreedyRun I B .standard S T) : ∀ q ∈ T \ S, AffordableAt I B S q := by
  induction h with
  | stop S _ => intro q hq; simp at hq
  | stop_early S p hv' _ _ => intro q hq; simp at hq
  | step_standard S T p _ hmax _ ih =>
    intro q hq
    rw [Finset.mem_sdiff] at hq
    by_cases hqp : q = p
    · subst hqp; exact hmax.1
    · have hq' : q ∈ T \ insert p S := by
        rw [Finset.mem_sdiff, Finset.mem_insert]; exact ⟨hq.1, by tauto⟩
      obtain ⟨hqn, hqc⟩ := ih q hq'
      obtain ⟨hpS, -⟩ := hmax.1
      refine ⟨fun h => hqn (Finset.mem_insert_of_mem h), ?_⟩
      have hc : costSet I (insert p S) = costSet I S + I.cost p := by
        unfold costSet; rw [Finset.sum_insert hpS]; ring
      have := I.cost_pos p
      rw [hc] at hqc; linarith
  | step_early S T p hv' _ _ _ _ => exact absurd hv' (by decide)

lemma sub_of_run (I : Instance n P) (B : ℝ) (v : GreedyVariant) {S T : Finset P}
    (h : GreedyRun I B v S T) : S ⊆ T := by
  induction h with
  | stop _ _ => exact subset_rfl
  | stop_early _ _ _ _ _ => exact subset_rfl
  | step_standard S' T' p' _ _ _ ih => exact (Finset.subset_insert p' S').trans ih
  | step_early S' T' p' _ _ _ _ ih => exact (Finset.subset_insert p' S').trans ih

end GreedySupportMono
end MixedPB

open MixedPB MixedPB.GreedySupportMono in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S T : Finset P) (p : P)
    (hmax : MaxSupportAffordable I B S p)
    (hrun : GreedyRun I B .standard (insert p S) T) :
    p ∈ T ∧ ∀ q ∈ T \ insert p S, (supporters I q).card ≤ (supporters I p).card := by
  have hsub : insert p S ⊆ T := sub_of_run I B _ hrun
  refine ⟨hsub (Finset.mem_insert_self p S), fun q hq => ?_⟩
  obtain ⟨hqn, hqc⟩ := added_affordable I B hrun q hq
  apply hmax.2 q
  obtain ⟨hpS, -⟩ := hmax.1
  refine ⟨fun h => hqn (Finset.mem_insert_of_mem h), ?_⟩
  have hc : costSet I (insert p S) = costSet I S + I.cost p := by
    unfold costSet; rw [Finset.sum_insert hpS]; ring
  have := I.cost_pos p
  rw [hc] at hqc; linarith
