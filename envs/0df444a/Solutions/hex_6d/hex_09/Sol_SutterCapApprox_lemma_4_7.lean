-- Prove2me | solution 1 for SutterCapApprox.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:35:40.237738+00:00
-- url     : https://prove2.me/submissions/27a5e488-c74a-4865-8e80-e2d8a89ff2c1

import Mathlib

set_option autoImplicit false

theorem solution (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (n : ℕ) :
    1 - (1 - η) ^ n ≤ (n : ℝ) * η := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η by linarith) n
  have e : (1 + (-η)) = 1 - η := by ring
  rw [e] at h
  linarith
