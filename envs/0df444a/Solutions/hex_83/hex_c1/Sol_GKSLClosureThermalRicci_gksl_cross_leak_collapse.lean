-- Prove2me | solution 1 for GKSLClosureThermalRicci.gksl_cross_leak_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:02:05.097876+00:00
-- url     : https://prove2.me/submissions/89d9662d-acf4-45e6-aaab-2e3b294f12f5

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (a0 s c0 kap : Int) (ha0 : a0 ≠ 0) (hs : 0 ≤ s) :
    let leak := -(a0 * a0 + s)
    leak ≤ -1 ∧ ∃ t : Int, 0 < t ∧ c0 + 2 * t * leak < kap := by
  have hsq : 1 ≤ a0 * a0 := by
    cases Int.lt_trichotomy a0 0 with
    | inl hlt =>
      have : 0 < (-a0) * (-a0) := Int.mul_pos (by omega) (by omega)
      have : (-a0) * (-a0) = a0 * a0 := by grind
      omega
    | inr hge =>
      cases hge with
      | inl heq => exact absurd heq ha0
      | inr hgt =>
        have : 0 < a0 * a0 := Int.mul_pos hgt hgt
        omega
  have hleak : -(a0 * a0 + s) ≤ -1 := by omega
  refine ⟨hleak, ?_⟩
  refine ⟨if c0 - kap ≥ 0 then c0 - kap + 1 else 1, by omega, ?_⟩
  split
  · rename_i hge
    have ht : 0 ≤ 2 * (c0 - kap + 1) := by omega
    have hmul : (2 * (c0 - kap + 1)) * (-(a0 * a0 + s)) ≤ (2 * (c0 - kap + 1)) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hleak ht
    omega
  · rename_i hlt
    have hmul : 2 * (-(a0 * a0 + s)) ≤ -2 := by omega
    have heq : 2 * 1 * -(a0 * a0 + s) = 2 * -(a0 * a0 + s) := by grind
    omega
