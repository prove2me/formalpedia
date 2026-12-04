-- Prove2me | solution 1 for LefebvreLemmas.nt_sylvester_frobenius_not_repr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:51:37.544975+00:00
-- url     : https://prove2.me/submissions/ac727bb6-3f43-40cc-8776-802bb28e5a82

import Mathlib

set_option autoImplicit false
theorem solution (a b : ℕ) (hab : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) (x y : ℕ) :
    a * x + b * y ≠ a * b - a - b := by
  intro h
  apply (frobeniusNumber_iff.mp (frobeniusNumber_pair hab ha hb)).1
  apply (AddSubmonoid.mem_closure_pair _ _ _).2
  exact ⟨x, y, by simpa only [nsmul_eq_mul, Nat.cast_id, Nat.cast_ofNat, Nat.mul_comm] using h⟩
