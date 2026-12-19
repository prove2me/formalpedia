-- Prove2me | solution 1 for SelectiveDisclosure.disclosed_initial_segment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:45:00.315586+00:00
-- url     : https://prove2.me/submissions/898fe7d3-b302-4433-9773-853a6caed67d

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy

open SelectiveDisclosure in
theorem solution {Θ : Type*} (x : Experiment Θ × ℕ) (g l : Hist Θ) :
    disclosed (x :: (g ++ l)) (Finset.Icc 1 g.length) = x :: g := by
  have key : ∀ (g l : Hist Θ) (k : ℕ), 1 ≤ k →
      ((g ++ l).zipIdx k).filter (fun y => decide (y.2 ∈ Finset.Icc k (k + g.length - 1))) =
        g.zipIdx k := by
    intro g
    induction g with
    | nil =>
      intro l k hk
      simp only [List.nil_append, List.length_nil, add_zero, List.zipIdx_nil]
      apply List.filter_eq_nil_iff.2
      intro y hy
      have := List.le_snd_of_mem_zipIdx hy
      simp only [Finset.mem_Icc, decide_eq_true_eq, not_and, not_le]
      omega
    | cons a g ih =>
      intro l k hk
      simp only [List.cons_append, List.zipIdx_cons, List.length_cons]
      rw [List.filter_cons, if_pos (by simp)]
      congr 1
      have := ih l (k + 1) (by omega)
      rw [← this]
      apply List.filter_congr
      intro y hy
      have := List.le_snd_of_mem_zipIdx hy
      simp only [Finset.mem_Icc, decide_eq_decide]
      omega
  simp only [disclosed]
  congr 1
  have h := key g l 1 le_rfl
  simp only [add_tsub_cancel_left] at h
  rw [h]
  exact List.zipIdx_map_fst 1 g
