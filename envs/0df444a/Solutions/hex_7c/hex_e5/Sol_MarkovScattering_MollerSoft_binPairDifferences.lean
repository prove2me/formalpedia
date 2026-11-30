-- Prove2me | solution 1 for MarkovScattering.MollerSoft.binPairDifferences
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:20:56.936683+00:00
-- url     : https://prove2.me/submissions/eae774da-e460-4c88-9d9c-8393fbd7ddfd

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem solution
    {ι : Type*} (s : Finset ι) (w A B : ι → ℝ) (hw : (∑ i ∈ s, w i) ≠ 0) :
    (∑ i ∈ s, w i * A i * B i) / (∑ i ∈ s, w i) -
      (∑ i ∈ s, w i * A i) * (∑ i ∈ s, w i * B i) / (∑ i ∈ s, w i) ^ 2 =
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (A i - A j) * (B i - B j)) /
      (2 * (∑ i ∈ s, w i) ^ 2) := by
  have hterm (i j : ι) :
      w i * w j * (A i - A j) * (B i - B j) =
      (w i * A i * B i) * w j - (w i * A i) * (w j * B j) -
      (w i * B i) * (w j * A j) + w i * (w j * A j * B j) := by ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  field_simp
  ring
