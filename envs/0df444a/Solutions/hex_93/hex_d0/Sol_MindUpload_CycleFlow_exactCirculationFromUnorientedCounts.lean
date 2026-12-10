-- Prove2me | solution 1 for MindUpload.CycleFlow.exactCirculationFromUnorientedCounts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:49:35.739434+00:00
-- url     : https://prove2.me/submissions/865c1286-031f-4acc-b04c-1bf6c0a37e88

import Mathlib.Data.Int.Basic
import Mathlib.Order.MinMax

theorem solution (a b c d e k : ℤ) :
    (∃ x y z : ℤ,
      0 ≤ x ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ b ∧ 0 ≤ z ∧ z ≤ c ∧
      d = (2*x - a) - (2*z - c) ∧
      e = (2*y - b) - (2*x - a) ∧
      k = 2*(x+y+z) - (a+b+c)) ↔
    let p := e+b-a
    let q := c-a-d
    let u := p/2
    let v := q/2
    let t := k+a+b+c-2*u-2*v
    p % 2 = 0 ∧ q % 2 = 0 ∧ t % 6 = 0 ∧
      max 0 (max (-u) (-v)) ≤ t/6 ∧ t/6 ≤ min a (min (b-u) (c-v)) := by
  dsimp only
  constructor
  · rintro ⟨x, y, z, hx0, hxa, hy0, hyb, hz0, hzc, hd, he, hk⟩
    subst hd he hk
    have hu : (2 * y - b - (2 * x - a) + b - a) / 2 = y - x := by omega
    have hv : (c - a - (2 * x - a - (2 * z - c))) / 2 = z - x := by omega
    simp only [hu, hv]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · have : (2 * (x + y + z) - (a + b + c) + a + b + c - 2 * (y - x) - 2 * (z - x)) / 6 = x := by omega
      rw [this]; simp only [max_le_iff]; omega
    · have : (2 * (x + y + z) - (a + b + c) + a + b + c - 2 * (y - x) - 2 * (z - x)) / 6 = x := by omega
      rw [this]; simp only [le_min_iff]; omega
  · rintro ⟨hp, hq, ht, hlo, hhi⟩
    simp only [max_le_iff, le_min_iff] at hlo hhi
    refine ⟨(k+a+b+c-2*((e+b-a)/2)-2*((c-a-d)/2))/6,
      (k+a+b+c-2*((e+b-a)/2)-2*((c-a-d)/2))/6 + (e+b-a)/2,
      (k+a+b+c-2*((e+b-a)/2)-2*((c-a-d)/2))/6 + (c-a-d)/2, ?_⟩
    omega
