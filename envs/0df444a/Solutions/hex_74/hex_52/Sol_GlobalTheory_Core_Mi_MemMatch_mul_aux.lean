-- Prove2me | solution 1 for GlobalTheory.Core.Mi.MemMatch.mul_aux
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:28:05.504138+00:00
-- url     : https://prove2.me/submissions/7a6b6856-178d-4773-912e-d862c4848045

import Mathlib
theorem solution {G : Type} [Group G] (t x y : G) : t⁻¹ * (x * y) * t = (t⁻¹ * x * t) * (t⁻¹ * y * t) := by
  group
