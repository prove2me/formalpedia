-- Prove2me | solution 1 for BatchMaxService.Metric.oneBatchSchedule_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:14:25.696664+00:00
-- url     : https://prove2.me/submissions/2716ade0-4624-4cac-8b6a-0b92b06000a9

import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput
open BatchMaxService.Metric
theorem M_foldl_max_ge_init (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => exact le_trans (le_max_left a x) (ih _)
theorem M_foldl_max_ge_mem (l : List ℝ) (a x : ℝ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (M_foldl_max_ge_init _ _)
    · exact ih _ hx
theorem solution {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n) :
    Feasible I (oneBatchSchedule I) := by
  classical
  unfold oneBatchSchedule
  by_cases hI : I.ids = ∅
  · simp only [hI, if_true]
    refine ⟨trivial, by simp, List.Pairwise.nil, by simp [hI]⟩
  · simp only [hI, if_false]
    refine ⟨?_, ?_, List.pairwise_singleton _ _, by simp⟩
    · refine ⟨M_foldl_max_ge_init _ _, by simp, trivial⟩
    · intro e he q hq
      simp only [List.mem_singleton] at he
      subst he
      refine ⟨hq, ?_, ?_⟩
      · exact M_foldl_max_ge_mem _ _ _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
      · simp only [List.mem_cons, List.mem_map, Finset.mem_sort]
        exact Or.inr ⟨q, hq, rfl⟩
