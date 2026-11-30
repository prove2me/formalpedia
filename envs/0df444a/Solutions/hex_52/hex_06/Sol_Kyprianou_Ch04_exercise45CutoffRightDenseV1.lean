-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45CutoffRightDenseV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:36:33.083016+00:00
-- url     : https://prove2.me/submissions/2e625522-7229-4991-91d2-c899408c368c

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    (b : ℝ) (hb : 0 < b) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i ∧ r i < b) ∧
      (∀ a : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε →
        ∃ i, a ≤ r i ∧ dist (r i) a < ε) := by
  classical
  obtain ⟨d,hd⟩ := Set.countable_iff_exists_subset_range.mp
    (Set.countable_range (fun q : ℚ => (q:ℝ)))
  have hrat (a c : ℝ) (hac : a < c) : ∃ n, a < d n ∧ d n < c := by
    obtain ⟨q,hq,hqc⟩ := exists_rat_btwn hac
    obtain ⟨n,hn⟩ := hd ⟨q,rfl⟩
    exact ⟨n,hn.symm ▸ hq,hn.symm ▸ hqc⟩
  let r : ℕ → ℝ := fun i => if 0 < d i ∧ d i < b then d i else b/2
  refine ⟨r,?_,?_⟩
  · intro i
    dsimp [r]
    split
    · assumption
    · constructor <;> linarith
  · intro a ha hab ε hε
    obtain ⟨i,hi,hii⟩ := hrat a (min b (a+ε)) (lt_min hab (by linarith))
    have hdb := hii.trans_le (min_le_left _ _)
    have hde := hii.trans_le (min_le_right _ _)
    have he : r i = d i := if_pos ⟨ha.trans hi,hdb⟩
    refine ⟨i,?_,?_⟩
    · rw [he]
      exact hi.le
    · rw [he,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hi.le)]
      linarith
