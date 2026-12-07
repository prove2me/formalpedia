-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.driver_upper_observations_are_rationally_visible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:58:01.749756+00:00
-- url     : https://prove2.me/submissions/b46772e7-8023-4a43-87cd-b192f66445e8

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (X : Time → ℝ) (L : Mass) (z : ℝ)
    (hX : ∀ t, ContinuousWithinAt X (Ici t) t) :
    let V (t : Time) := if (t : Mass) < L then (X t,0) else ((0,1) : ℝ × ℝ)
    ∀ (t : Time) (a : Mass), (V t).2 = 0 → z < (V t).1 → (t : Mass) < a →
      ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
        (V (Real.toNNReal (q : ℝ))).2 = 0 ∧ z < (V (Real.toNNReal (q : ℝ))).1 := by
  let V (t : Time) := if (t : Mass) < L then (X t,0) else ((0,1) : ℝ × ℝ)
  dsimp only
  intro t a ht hz ha
  have htL : (t : Mass) < L := by
    by_contra h
    change (V t).2 = 0 at ht
    simp [V,h] at ht
  have hz' : z < X t := by simpa [V,htL] using hz
  have hNear : ∀ᶠ u : Time in 𝓝[≥] t, (u : Mass) < min a L :=
    nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds (lt_min ha htL)))
  have hb : ∀ᶠ u : Time in 𝓝[≥] t, z < X u := (hX t).eventually (lt_mem_nhds hz')
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhdsWithin_iff.mp (hNear.and hb)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ)+ε by linarith)
  let r := Real.toNNReal (q : ℝ)
  have hr : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)
  have htr : t ≤ r := by rw [← NNReal.coe_le_coe,hr]; exact hq.le
  have hDist : r ∈ Metric.ball t ε := by
    rw [Metric.mem_ball,NNReal.dist_eq,hr,abs_of_nonneg (sub_nonneg.mpr hq.le)]
    linarith
  obtain ⟨hrM,hrZ⟩ := hBall ⟨hDist,htr⟩
  have hrL := hrM.trans_le (min_le_right _ _)
  refine ⟨q,hrM.trans_le (min_le_left _ _),?_⟩
  change (V r).2 = 0 ∧ z < (V r).1
  simp [V,hrL,hrZ]
