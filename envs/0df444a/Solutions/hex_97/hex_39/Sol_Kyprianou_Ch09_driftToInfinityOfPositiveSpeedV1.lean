-- Prove2me | solution 1 for Kyprianou.Ch09.driftToInfinityOfPositiveSpeedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:37:16.400964+00:00
-- url     : https://prove2.me/submissions/dbe7533d-bb76-4de5-8388-b1d2e5c499f6

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.OrderClosedExtr

open Filter
open scoped NNReal
set_option autoImplicit false

theorem solution (x : ℝ≥0 → ℝ) (m : ℝ) (hm : 0 < m)
    (h : Tendsto (fun t : ℝ≥0 => x t / (t : ℝ)) atTop (nhds m)) :
    Tendsto x atTop atTop := by
  have hd : 0 < m/2 := by linarith
  have hhalf : m/2 < m := by linarith
  have hmono : ∀ᶠ t : ℝ≥0 in atTop, (m/2) * (t : ℝ) ≤ x t := by
    filter_upwards [h.eventually (eventually_gt_nhds hhalf), eventually_ge_atTop (1 : ℝ≥0)]
      with t ht hT
    have ht0 : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le hT)
    exact ((lt_div_iff₀ ht0).mp ht).le
  exact tendsto_atTop_mono' atTop hmono
    (Tendsto.const_mul_atTop hd (NNReal.tendsto_coe_atTop.mpr tendsto_id))
