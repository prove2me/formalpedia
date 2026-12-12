-- Prove2me | solution 2 for BesselTuranWronskianV3.determinant_ordering_from_phi_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:14:21.884783+00:00
-- url     : https://prove2.me/submissions/fa2c744c-a915-42ff-a9ce-ad6fb77d06ff

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (A B : Nat -> Int)
    (hB : ∀ k, 1 ≤ k -> 0 < B k)
    (hstep : ∀ k, 1 ≤ k -> A k * B (k + 1) < A (k + 1) * B k) :
    ∀ m n, 1 ≤ m -> m < n -> A m * B n < A n * B m := by
  intro m n hm hlt
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hmk : m = k
    · subst hmk
      exact hstep m hm
    · have hmltk : m < k := by omega
      have h1 : A m * B k < A k * B m := ih hmltk
      have h2 : A k * B (k + 1) < A (k + 1) * B k := hstep k (by omega)
      have hBm : 0 < B m := hB m hm
      have hBk : 0 < B k := hB k (by omega)
      have hBk1 : 0 < B (k + 1) := hB (k + 1) (by omega)
      have hmul1 : A m * B k * B (k + 1) < A k * B m * B (k + 1) := by
        have : 0 < (A k * B m - A m * B k) * B (k + 1) := Int.mul_pos (by omega) hBk1
        grind
      have hmul2 : A k * B (k + 1) * B m < A (k + 1) * B k * B m := by
        have : 0 < (A (k + 1) * B k - A k * B (k + 1)) * B m := Int.mul_pos (by omega) hBm
        grind
      have hcomb : 0 < B k * (A (k + 1) * B m - A m * B (k + 1)) := by grind
      by_cases hg : A m * B (k + 1) < A (k + 1) * B m
      · exact hg
      · have : B k * (A (k + 1) * B m - A m * B (k + 1)) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
