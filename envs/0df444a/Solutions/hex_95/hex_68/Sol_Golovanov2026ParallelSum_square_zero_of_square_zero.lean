-- Prove2me | solution 1 for Golovanov2026ParallelSum.square_zero_of_square_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:15:02.550154+00:00
-- url     : https://prove2.me/submissions/fd8b9779-ae6a-49a0-8583-c8d5075e53b3

import Mathlib
theorem solution {R : Type*} [Ring R] (N G : R) (h : N ^ 2 = 0) :
    (N - N * G * N) ^ 2 = 0 := by
  have h' : N * N = 0 := by simpa [sq] using h
  have a : N * N * G * N = 0 := by rw [h']; simp
  have b : N * G * N * N = 0 := by rw [mul_assoc, h']; simp
  have c : N * G * N * (N * G * N) = 0 := by
    calc N * G * N * (N * G * N) = N * G * (N * N) * G * N := by noncomm_ring
      _ = 0 := by rw [h']; simp
  have e : N * (N * G * N) = N * N * G * N := by noncomm_ring
  rw [sq, sub_mul, mul_sub, mul_sub, e, a, b, c, h']; simp
