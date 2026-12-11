-- Prove2me | solution 1 for QuantumMorphogenesis.T16_isotropic_xy_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:20:39.464423+00:00
-- url     : https://prove2.me/submissions/c0c973ed-ecb4-4972-8979-b2f46fbd43d7

import Mathlib

theorem solution (cx w0 z0 g : Int) :
    let a := cx * z0 - w0
    let b := w0 - cx * z0
    (a + b) * (a + b) - 4 * (g * g) ≤ 0 := by
  intro a b
  have : a + b = 0 := by simp only [a, b]; ring
  rw [this]; nlinarith [mul_self_nonneg g]
