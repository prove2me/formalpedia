-- Prove2me | solution 1 for BesselTuranWronskianV3.determinant_ordering_from_phi_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:14:17.544159+00:00
-- url     : https://prove2.me/submissions/18a6b246-1267-4de2-83bb-d55170b5b509

import Mathlib
import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3
theorem solution (A B : Nat -> Int)
    (hB : ∀ k, 1 ≤ k -> 0 < B k)
    (hstep : ∀ k, 1 ≤ k -> A k * B (k + 1) < A (k + 1) * B k) :
    ∀ m n, 1 ≤ m -> m < n -> A m * B n < A n * B m := by
  intro m n hm hmn
  induction n, hmn using Nat.le_induction with
  | base => exact hstep m hm
  | succ n hmn ih =>
    have h1 := hB m hm
    have h2 := hB n (by omega)
    have h3 := hB (n+1) (by omega)
    have h4 := hstep n (by omega)
    -- A m B(n+1) B n < A n B m B(n+1) < A(n+1) B n B m
    have e1 : A m * B n * B (n+1) < A n * B m * B (n+1) := mul_lt_mul_of_pos_right ih h3
    have e2 : A n * B (n+1) * B m < A (n+1) * B n * B m := mul_lt_mul_of_pos_right h4 h1
    have : (A m * B (n+1)) * B n < (A (n+1) * B m) * B n := by nlinarith
    exact lt_of_mul_lt_mul_right this h2.le
