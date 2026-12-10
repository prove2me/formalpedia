-- Prove2me | solution 1 for GlobalTheory.Core.Mi.MemMatch.conj_central_mul_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:34:02.53748+00:00
-- url     : https://prove2.me/submissions/056d8813-86af-48f4-a203-04a364ba0b12

import Mathlib
theorem solution {G : Type} [Group G] (b a h : G) (ha : a ∈ Subgroup.center G) : b * a * h * (b * a)⁻¹ = b * h * b⁻¹ := by
  have hc : a * h = h * a := (Subgroup.mem_center_iff.mp ha h).symm
  calc b * a * h * (b * a)⁻¹ = b * (a * h) * a⁻¹ * b⁻¹ := by group
    _ = b * (h * a) * a⁻¹ * b⁻¹ := by rw [hc]
    _ = b * h * b⁻¹ := by group
