-- Prove2me | solution 1 for Kyprianou.Ch05.positiveTimeTailSupTendstoV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:37:52.1766+00:00
-- url     : https://prove2.me/submissions/40d01ae6-b75e-42da-8819-851e8fc9a625

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Delayed positive-time suprema converge as the delay tends to zero. -/
theorem solution
    (g : ℝ≥0 → ℝ≥0∞) (s : ℕ → ℝ≥0)
    (hs : Tendsto s atTop (nhds 0)) :
    Tendsto (fun n => ⨆ t : Ioi (s n), g t) atTop
      (nhds (⨆ t : Ioi (0 : ℝ≥0), g t)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨t, ht⟩ := lt_iSup_iff.mp ha
    filter_upwards [hs.eventually (eventually_lt_nhds t.property)] with n hn
    exact ht.trans_le (le_iSup (fun u : Ioi (s n) => g u) ⟨t, hn⟩)
  · intro a ha
    apply Eventually.of_forall
    intro n
    refine lt_of_le_of_lt (iSup_le fun t => ?_) ha
    exact le_iSup (fun u : Ioi (0 : ℝ≥0) => g u)
      ⟨t, (zero_le : 0 ≤ s n).trans_lt t.property⟩

