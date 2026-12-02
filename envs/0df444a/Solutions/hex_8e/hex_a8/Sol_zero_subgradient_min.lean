-- Prove2me | solution 1 for zero_subgradient_min
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:57:00.812536+00:00
-- url     : https://prove2.me/submissions/32d46dc4-8dbe-417d-8d88-b48b8ffd5bdf

import Definitions.hex_af.hex_eb.Def_ShorNonsmooth_AlmostDiff_IsSubgradient
import Definitions.hex_9f.hex_a8.Def_ShorNonsmooth_SubgradMethod_SubgradientMethod
set_option autoImplicit false

open ShorNonsmooth.SubgradMethod

theorem solution {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : ShorNonsmooth.AlmostDiff.IsSubgradient f x 0) : x ∈ MinSet f := by
  intro y
  have h := hg y
  simpa only [inner_zero_left, sub_nonneg] using h
