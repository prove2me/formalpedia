-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.finite_strict_exit_times_cannot_tie
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:19:04.132515+00:00
-- url     : https://prove2.me/submissions/b2115047-3404-49a7-a365-56bcca4ec6f8

import Theorems.hex_46.hex_1e.Thm_Kyprianou_Ch10_Exercise102Repair_finite_strict_lower_inf_right_bound
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem solution (f : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t) (y z : ℝ) (hyz : y < z)
    (hFin : sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ z < f t.toNNReal} ≠ ⊤) :
    sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < y} ≠
      sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ z < f t.toNNReal} := by
  let L := {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < y}
  let U := {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ z < f t.toNNReal}
  change sInf L ≠ sInf U
  intro he
  have HL := Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_inf_right_bound f hR y (by rwa [show sInf L = sInf U from he])
  change f (sInf L).toNNReal ≤ y at HL
  have hU : {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ -f t.toNNReal < -z} = U := by
    ext t
    simp [U]
  have HU := Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_inf_right_bound (fun t => -f t) (fun t => (hR t).neg) (-z)
    (by simpa only [hU] using hFin)
  rw [hU,← he] at HU
  exact hyz.not_ge ((neg_le_neg_iff.mp HU).trans HL)

