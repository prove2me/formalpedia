-- Prove2me | solution 2 for DualChowExtensions.nullity_le3_wd_quadratic_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:17:20.932429+00:00
-- url     : https://prove2.me/submissions/aee489ee-c5df-4582-8d93-9ef1645cf16b

import Mathlib
import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (u x0 x1 x2 x3 : Int)
    (hu : 1 ≤ u) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    let a0 : Int := 24
    let a1 : Int := 24 * u
    let a2 : Int := 12 * u * (u + 1)
    let a3 : Int := 4 * u * (u + 1) * (u + 2)
    let s1 : Int := 24
    let s2 : Int := 24 * (u + 1)
    let s3 : Int := 12 * (u + 1) * (u + 2)
    let t0 : Int := 24 * (u - 1)
    let t1 : Int := 12 * u * (u - 1)
    let t2 : Int := 4 * (u + 1) * u * (u - 1)
    let t3 : Int := (u + 2) * (u + 1) * u * (u - 1)
    let Ψjp := a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3
    let dΨ  := s1 * x1 + s2 * x2 + s3 * x3
    let Tu  := t0 * x0 + t1 * x1 + t2 * x2 + t3 * x3
    dΨ * Tu ≤ Ψjp * Ψjp := by
  intro a0 a1 a2 a3 s1 s2 s3 t0 t1 t2 t3 Ψjp dΨ Tu
  obtain ⟨v, hv0, rfl⟩ : ∃ v : Int, 0 ≤ v ∧ u = v + 1 := ⟨u - 1, by omega, by ring⟩
  simp only [Ψjp, dΨ, Tu, a0, a1, a2, a3, s1, s2, s3, t0, t1, t2, t3]
  have hsq := sq_nonneg (24 * x0 - 2 * ((v - 2) * (v + 2) * (v + 3)) * x3)
  have hR : 0 ≤ 4 * (v + 1) * (v + 2) ^ 2 * (v + 3) ^ 2 * (v + 4) - 4 * ((v - 2) * (v + 2) * (v + 3)) ^ 2 := by
    have : 4 * (v + 1) * (v + 2) ^ 2 * (v + 3) ^ 2 * (v + 4) - 4 * ((v - 2) * (v + 2) * (v + 3)) ^ 2 = 4 * (v + 2) ^ 2 * (v + 3) ^ 2 * (9 * v) := by ring
    rw [this]; positivity
  have h1 : 0 ≤ x3 * x3 * (4 * (v + 1) * (v + 2) ^ 2 * (v + 3) ^ 2 * (v + 4) - 4 * ((v - 2) * (v + 2) * (v + 3)) ^ 2) := by positivity
  have p01 : 0 ≤ 576 * (v + 2) * (x0 * x1) := by positivity
  have p02 : 0 ≤ 576 * (v + 2) * (x0 * x2) := by positivity
  have p11 : 0 ≤ 288 * (v + 1) * (v + 2) * (x1 * x1) := by positivity
  have p12 : 0 ≤ 192 * (v + 1) * (v + 2) * (v + 3) * (x1 * x2) := by positivity
  have p13 : 0 ≤ 24 * (v + 1) * (v + 2) * (v + 3) * (v + 8) * (x1 * x3) := by positivity
  have p22 : 0 ≤ 48 * (v + 1) * (v + 2) ^ 2 * (v + 3) * (x2 * x2) := by positivity
  have p23 : 0 ≤ 24 * (v + 1) * (v + 2) ^ 2 * (v + 3) * (v + 4) * (x2 * x3) := by positivity
  nlinarith [hsq, h1, p01, p02, p11, p12, p13, p22, p23]
