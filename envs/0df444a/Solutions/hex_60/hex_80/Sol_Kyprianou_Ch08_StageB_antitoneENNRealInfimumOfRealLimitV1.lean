-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.antitoneENNRealInfimumOfRealLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:02:07.627926+00:00
-- url     : https://prove2.me/submissions/dd5713ce-5290-4b56-8244-f1b07b462d55

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

open Filter Topology
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (g : ℕ → ℝ≥0∞) (f : ℕ → ℝ) (z : ℝ)
    (hg : Antitone g) (he : ∀ n, g n = ENNReal.ofReal (f n))
    (hf : Tendsto f atTop (𝓝 z)) :
    (⨅ n, g n) = ENNReal.ofReal z := by
  have h : Tendsto g atTop (𝓝 (ENNReal.ofReal z)) := by
    exact (ENNReal.tendsto_ofReal hf).congr' (Eventually.of_forall fun n => (he n).symm)
  exact tendsto_nhds_unique (tendsto_atTop_iInf hg) h
