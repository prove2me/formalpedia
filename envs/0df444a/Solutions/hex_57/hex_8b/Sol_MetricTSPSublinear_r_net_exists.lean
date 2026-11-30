-- Prove2me | solution 1 for MetricTSPSublinear.r_net_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:03:41.305147+00:00
-- url     : https://prove2.me/submissions/58b2c14d-6799-444f-a824-9a64d3ceb905

import Mathlib

theorem solution {X : Type} [PseudoMetricSpace X] [DecidableEq X] (V : Finset X) (r : ℝ) (hr : 0 ≤ r) :
    ∃ N ⊆ V, (∀ v ∈ V, ∃ u ∈ N, dist v u ≤ r) ∧ (∀ u ∈ N, ∀ w ∈ N, u ≠ w → r < dist u w) := by
  classical
  set Sep : Finset (Finset X) := V.powerset.filter
    (fun N => ∀ u ∈ N, ∀ w ∈ N, u ≠ w → r < dist u w) with hSep
  have hne : Sep.Nonempty := ⟨∅, by simp [hSep]⟩
  obtain ⟨N, hN, hmax⟩ := Sep.exists_max_image Finset.card hne
  rw [hSep, Finset.mem_filter, Finset.mem_powerset] at hN
  obtain ⟨hNV, hNsep⟩ := hN
  refine ⟨N, hNV, ?_, hNsep⟩
  intro v hv
  by_contra hfar
  push Not at hfar
  have hvN : v ∉ N := fun h => by have := hfar v h; simp at this; linarith
  have hins : insert v N ∈ Sep := by
    rw [hSep, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hv hNV, ?_⟩
    intro u hu w hw huw
    rw [Finset.mem_insert] at hu hw
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · exact absurd rfl huw
    · exact hfar w hw
    · rw [dist_comm]; exact hfar u hu
    · exact hNsep u hu w hw huw
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hvN] at this
  omega
