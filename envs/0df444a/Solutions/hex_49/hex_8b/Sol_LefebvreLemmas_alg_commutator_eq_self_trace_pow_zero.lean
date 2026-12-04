-- Prove2me | solution 1 for LefebvreLemmas.alg_commutator_eq_self_trace_pow_zero
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:40:27.636782+00:00
-- url     : https://prove2.me/submissions/9b31b068-1fa7-4cde-abe9-af89dc16d098

import Mathlib

set_option autoImplicit false

theorem solution {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n K) (h : A * B - B * A = A) (k : ℕ) (hk : 1 ≤ k) : (A ^ k).trace = 0 := by
  have key : ∀ m : ℕ, A ^ m * B - B * A ^ m = (m : K) • A ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : A ^ (m + 1) * B - B * A ^ (m + 1)
          = A * (A ^ m * B - B * A ^ m) + (A * B - B * A) * A ^ m := by
        rw [pow_succ']; noncomm_ring
      rw [e, ih, h, Matrix.mul_smul, ← pow_succ', Nat.cast_succ, add_smul, one_smul]
  have ht := congrArg Matrix.trace (key k)
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_smul, smul_eq_mul] at ht
  have hk0 : (k : K) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact (mul_eq_zero.mp ht.symm).resolve_left hk0
