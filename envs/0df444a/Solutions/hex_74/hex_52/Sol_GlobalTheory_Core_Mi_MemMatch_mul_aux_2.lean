-- Prove2me | solution 2 for GlobalTheory.Core.Mi.MemMatch.mul_aux
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:33:54.09132+00:00
-- url     : https://prove2.me/submissions/11d3ad98-e6ad-4340-a082-55cb2a824af7

import Mathlib
theorem solution {G : Type} [Group G] (t x y : G) : t⁻¹ * (x * y) * t = (t⁻¹ * x * t) * (t⁻¹ * y * t) := by
  group
