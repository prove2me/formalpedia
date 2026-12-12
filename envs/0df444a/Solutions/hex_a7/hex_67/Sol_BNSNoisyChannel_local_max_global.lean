-- Prove2me | solution 1 for BNSNoisyChannel.local_max_global
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:25:35.919787+00:00
-- url     : https://prove2.me/submissions/ab84002b-b21e-48b5-be4c-43ffdb0d0b47

import Mathlib

open Matrix Filter Topology
open scoped ComplexOrder

theorem solution {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {S : Set E} {f : E → ℝ}
    (hf : ConcaveOn ℝ S f) {x : E} (hx : x ∈ S) (hmax : IsLocalMaxOn f S x) :
    ∀ t ∈ S, f t ≤ f x := fun t ht =>
  (IsMaxOn.of_isLocalMaxOn_of_concaveOn hx hmax hf) ht
