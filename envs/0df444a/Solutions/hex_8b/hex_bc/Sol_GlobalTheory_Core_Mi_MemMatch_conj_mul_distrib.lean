-- Prove2me | solution 1 for GlobalTheory.Core.Mi.MemMatch.conj_mul_distrib
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:33:57.880488+00:00
-- url     : https://prove2.me/submissions/0c97ae42-0291-46e4-9218-a7c3b3d796f1

import Mathlib
theorem solution {G : Type} [Group G] (t x y : G) : t * (x * y) * t⁻¹ = (t * x * t⁻¹) * (t * y * t⁻¹) := by
  group
