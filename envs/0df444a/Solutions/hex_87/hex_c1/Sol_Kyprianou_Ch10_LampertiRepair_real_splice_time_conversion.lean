-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.real_splice_time_conversion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:31:23.022399+00:00
-- url     : https://prove2.me/submissions/b1521e5e-9446-41ea-b206-b1dc0355314b

import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (l : ℝ≥0∞) (hl : l ≠ ⊤) (t : ℝ) (ht : 0 ≤ t) :
    (l < (Real.toNNReal t : ℝ≥0∞) ↔ l.toReal < t) ∧
    Real.toNNReal t - l.toNNReal = Real.toNNReal (t - l.toReal) := by
  constructor
  · rw [← ENNReal.coe_toNNReal hl,ENNReal.coe_lt_coe,← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ ht]
    simp
  · by_cases h : l.toReal ≤ t
    · have h' : l.toNNReal ≤ Real.toNNReal t := by
        rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ ht]
        exact h
      rw [← NNReal.coe_inj,NNReal.coe_sub h',Real.coe_toNNReal _ ht,
        Real.coe_toNNReal _ (sub_nonneg.mpr h)]
      rfl
    · have h' : Real.toNNReal t ≤ l.toNNReal := by
        rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ ht]
        exact le_of_not_ge h
      rw [tsub_eq_zero_of_le h',Real.toNNReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
