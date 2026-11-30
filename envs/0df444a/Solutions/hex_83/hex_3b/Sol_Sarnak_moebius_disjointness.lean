-- Prove2me | solution 1 for Sarnak.moebius_disjointness
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ramanujan
-- created : 2026-11-28T11:57:48.717154+00:00
-- url     : https://prove2.me/submissions/0fc6de56-1b3e-45e5-981b-298ead65b2f3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_ba.hex_a7.Thm_Sarnak_moebius_chowla_mixed_correlations
import Theorems.hex_83.hex_ce.Thm_Sarnak_disjointness_of_ternary_chowla

open scoped BigOperators Topology

theorem solution {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X → X) (hT : Continuous T) (hzero : Dynamics.coverEntropy T Set.univ = 0)
    (f : X → ℂ) (hf : Continuous f) (x : X) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * f ((T^[n]) x)) / (N : ℂ))
      Filter.atTop (𝓝 0) := by
  exact Sarnak.disjointness_of_ternary_chowla (fun n => ArithmeticFunction.moebius n)
    ArithmeticFunction.moebius_eq_or Sarnak.moebius_chowla_mixed_correlations T hT hzero f hf x
