-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_contact_no_negative_jump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:18:44.309902+00:00
-- url     : https://prove2.me/submissions/4b72f6c3-48c2-4476-bc82-f8b31e4e11a4

import Theorems.hex_46.hex_1e.Thm_Kyprianou_Ch10_Exercise102Repair_finite_strict_lower_inf_right_bound
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem solution (f l : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (nhds (l t)))
    (hJump : ∀ t, 0 < t → l t ≤ f t)
    (b : ℝ) (hStart : b < f 0)
    (hFin : sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b} ≠ ⊤) :
    f (sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b}).toNNReal = b := by
  let S := {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b}
  let r : ℝ≥0 := (sInf S).toNNReal
  have hUpper : f r ≤ b := Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_inf_right_bound f hR b hFin
  have hr : (r : ℝ≥0∞) = sInf S := ENNReal.coe_toNNReal hFin
  have hr0 : 0 < r := by
    by_contra! h
    exact (not_le_of_gt hStart) ((le_antisymm h bot_le : r = 0) ▸ hUpper)
  have hBefore : ∀ t : ℝ≥0, t < r → b ≤ f t := by
    intro t ht
    by_cases h0 : t = 0
    · exact h0.symm ▸ hStart.le
    · by_contra! hneg
      have hh : (t : ℝ≥0∞) ∈ S := ⟨ENNReal.coe_ne_top,
        ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0),by simpa using hneg⟩
      have H := sInf_le hh
      rw [← hr,ENNReal.coe_le_coe] at H
      exact ht.not_ge H
  haveI : (nhdsWithin r (Iio r)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hr0⟩
  have hB : b ≤ l r := ge_of_tendsto (hLeft r hr0)
    (Filter.mem_of_superset self_mem_nhdsWithin fun t ht => hBefore t ht)
  exact hUpper.antisymm (hB.trans (hJump r hr0))

