-- Prove2me | solution 1 for LefebvreLemmas.alg_mul_eq_add_imp_comm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:44:17.48864+00:00
-- url     : https://prove2.me/submissions/20bc3e8a-d4e7-47aa-85c5-a33650ea41b8

import Mathlib

set_option autoImplicit false
theorem solution {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) (h : A * B = A + B) : A * B = B * A := by
  have hp : (A - 1) * (B - 1) = 1 := by
    simp [sub_mul, mul_sub, h]
    <;> abel
  have hq := mul_eq_one_comm.mp hp
  linear_combination (norm := noncomm_ring) h - hq
