-- Prove2me | solution 1 for AHU.FFT.lemma_7_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:45:54.778513+00:00
-- url     : https://prove2.me/submissions/5fd3d4ed-eb23-4a67-a309-7c46f26de011

import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

theorem solution (ω : ℤ) (p l : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i < l, 0 ≤ a i ∧ a i < ω ^ p) :
    (∑ i ∈ Finset.range l, a i * ω ^ (p * i)) ≡
      ∑ i ∈ Finset.range l, a i * (-1) ^ i [ZMOD ω ^ p + 1] := by
  have hbase : ω ^ p ≡ -1 [ZMOD ω ^ p + 1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by ring⟩
  clear ha
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    apply ih.add
    simpa only [pow_mul] using (hbase.pow l).mul_left (a l)
