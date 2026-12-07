-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.right_open_observed_on_positive_rational
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:18:16.633464+00:00
-- url     : https://prove2.me/submissions/bf8d05b8-cfc9-4ad5-959b-cc3f15caaf5b

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    (Z : ℝ≥0 → ℝ) (hZ : ∀ t, ContinuousWithinAt Z (Ici t) t)
    (t : ℝ≥0) (U : Set ℝ) (hU : IsOpen U) (h : Z t ∈ U) :
    ∃ q : ℚ, 0 < q ∧ (t : ℝ) < (q : ℝ) ∧ Z (Real.toNNReal (q : ℝ)) ∈ U := by
  have hn := (hZ t).eventually (hU.mem_nhds h)
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hn
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + d by linarith)
  have hqr : (0 : ℝ) < (q : ℝ) := t.coe_nonneg.trans_lt hq
  let r : ℝ≥0 := Real.toNNReal (q : ℝ)
  have hrR : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqr.le
  have htr : t ≤ r := by rw [← NNReal.coe_le_coe,hrR]; exact hq.le
  have hD : r ∈ Metric.ball t d := by
    rw [Metric.mem_ball,NNReal.dist_eq,hrR,abs_of_nonneg (sub_nonneg.mpr hq.le)]
    linarith
  exact ⟨q,by exact_mod_cast hqr,hq,hBall ⟨hD,htr⟩⟩

