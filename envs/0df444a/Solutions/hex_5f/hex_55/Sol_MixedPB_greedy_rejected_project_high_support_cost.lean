-- Prove2me | solution 1 for MixedPB.greedy_rejected_project_high_support_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:26:14.038092+00:00
-- url     : https://prove2.me/submissions/0c262bfd-5223-4bef-83eb-a6d79edcb24b

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB.GreedyHigh

open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem run_mono (I : Instance n P) (B_G : ℝ) (v : GreedyVariant) (S T : Finset P)
    (h : GreedyRun I B_G v S T) : S ⊆ T := by
  induction h with
  | stop S _ => exact le_rfl
  | stop_early S _ _ _ _ => exact le_rfl
  | step_standard S T p _ _ _ ih => exact (Finset.subset_insert _ _).trans ih
  | step_early S T p _ _ _ _ ih => exact (Finset.subset_insert _ _).trans ih

theorem costSet_mono (I : Instance n P) (A B : Finset P) (h : A ⊆ B) :
    costSet I A ≤ costSet I B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun q _ _ => (I.cost_pos q).le

theorem main (I : Instance n P) (B_G : ℝ) (p : P) (S T : Finset P)
    (h : GreedyRun I B_G .standard S T)
    (hS : ∀ q ∈ S, (supporters I p).card ≤ (supporters I q).card) (hp : p ∉ T) :
    B_G < costSet I (T.filter fun q => (supporters I p).card ≤ (supporters I q).card) +
      I.cost p := by
  induction h with
  | stop S hstop =>
    have := hstop p hp
    have heq : S.filter (fun q => (supporters I p).card ≤ (supporters I q).card) = S :=
      Finset.filter_true_of_mem hS
    rw [heq]; exact this
  | stop_early S q hv _ _ => exact absurd hv (by decide)
  | step_standard S T q _ hmax hrest ih =>
    by_cases haff : AffordableAt I B_G S p
    · apply ih _ hp
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact hmax.2 p haff
      · exact hS r hr
    · have hpS : p ∉ S := fun h => hp (run_mono I B_G _ _ _ hrest (Finset.mem_insert_of_mem h))
      have hlt : B_G < costSet I S + I.cost p := by
        by_contra hle; push_neg at hle; exact haff ⟨hpS, hle⟩
      have hsub : S ⊆ T.filter fun q => (supporters I p).card ≤ (supporters I q).card := by
        intro r hr
        exact Finset.mem_filter.2
          ⟨run_mono I B_G _ _ _ hrest (Finset.mem_insert_of_mem hr), hS r hr⟩
      linarith [costSet_mono I _ _ hsub]
  | step_early S T q hv _ _ _ _ => exact absurd hv (by decide)

end MixedPB.GreedyHigh

open MixedPB MixedPB.GreedyHigh in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P)
    (h : IsGreedyOutcome I .standard B_G ∅ P₀) (p : P) (hp : p ∉ P₀) :
    B_G < costSet I (P₀.filter fun q => (supporters I p).card ≤ (supporters I q).card) +
      I.cost p :=
  main I B_G p ∅ P₀ h (by simp) hp
