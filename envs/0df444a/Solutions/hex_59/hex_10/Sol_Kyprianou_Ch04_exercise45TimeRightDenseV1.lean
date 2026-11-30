-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45TimeRightDenseV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:36:32.748458+00:00
-- url     : https://prove2.me/submissions/f8f51a9e-cb38-4fcf-ad58-403d68872b18

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    (T : NNReal) :
    ∃ s : ℕ → NNReal, (∀ j, s j ≤ T) ∧
      (∀ t ≤ T, ∀ ε : ℝ, 0 < ε →
        ∃ j, t ≤ s j ∧ dist (s j) t < ε) := by
  classical
  obtain ⟨d,hd⟩ := Set.countable_iff_exists_subset_range.mp
    (Set.countable_range (fun q : ℚ => (q:ℝ)))
  have hrat (a c : ℝ) (hac : a < c) : ∃ n, a < d n ∧ d n < c := by
    obtain ⟨q,hq,hqc⟩ := exists_rat_btwn hac
    obtain ⟨n,hn⟩ := hd ⟨q,rfl⟩
    exact ⟨n,hn.symm ▸ hq,hn.symm ▸ hqc⟩
  let s : ℕ → NNReal := fun i => min T (d i).toNNReal
  refine ⟨s,fun j => min_le_left _ _,?_⟩
  intro t ht ε hε
  obtain ⟨i,hi,hii⟩ := hrat (t:ℝ) ((t:ℝ)+ε) (by linarith)
  have hco : ((d i).toNNReal:ℝ) = d i :=
    Real.coe_toNNReal _ (t.coe_nonneg.trans hi.le)
  have htD : t ≤ (d i).toNNReal := by
    change (t:ℝ) ≤ ((d i).toNNReal:ℝ)
    rw [hco]
    exact hi.le
  have hts : t ≤ s i := le_min ht htD
  refine ⟨i,hts,?_⟩
  change |(s i:ℝ)-(t:ℝ)| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ) ≤ (s i:ℝ) from hts))]
  have hsD : (s i:ℝ) ≤ d i := by
    rw [← hco]
    exact_mod_cast (min_le_right T (d i).toNNReal)
  linarith
