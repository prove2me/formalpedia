-- Prove2me | solution 1 for LefebvreLemmas.alg_commutator_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:44:05.9353+00:00
-- url     : https://prove2.me/submissions/cfbce02a-bf6b-45d5-9bdf-66fc7afa9742

import Mathlib

set_option autoImplicit false
theorem solution {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin n) (Fin n) K) : A * B - B * A ≠ 1 := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Matrix.trace_one, Fintype.card_fin] at ht
  exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) ht.symm
