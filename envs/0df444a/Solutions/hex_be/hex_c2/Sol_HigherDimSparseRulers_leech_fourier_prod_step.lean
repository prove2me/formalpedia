-- Prove2me | solution 1 for HigherDimSparseRulers.leech_fourier_prod_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:43:43.921282+00:00
-- url     : https://prove2.me/submissions/fc774e06-cfd5-4219-b988-995c039a498a

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (Q C P s : Int)
    (hQ : 0 ≤ Q) (hC0 : 0 ≤ C) (hCQ : C ≤ Q)
    (hPlo : -C ≤ P) (hPhi : P ≤ Q)
    (hslo : -C ≤ s) (hshi : s ≤ Q) :
    -C * Q ≤ P * s ∧ P * s ≤ Q * Q := by
  by_cases hs : 0 ≤ s
  · constructor
    · have h1 : -C * s ≤ P * s := Int.mul_le_mul_of_nonneg_right hPlo hs
      have h2 : -C * Q ≤ -C * s := by
        have hcs : C * s ≤ C * Q := Int.mul_le_mul_of_nonneg_left hshi hC0
        rw [Int.neg_mul, Int.neg_mul]
        omega
      exact Int.le_trans h2 h1
    · have h1 : P * s ≤ Q * s := Int.mul_le_mul_of_nonneg_right hPhi hs
      have h2 : Q * s ≤ Q * Q := Int.mul_le_mul_of_nonneg_left hshi hQ
      exact Int.le_trans h1 h2
  · have hsneg : 0 ≤ -s := by omega
    have hns_le_C : -s ≤ C := by omega
    constructor
    · have h1 : P * (-s) ≤ Q * (-s) := Int.mul_le_mul_of_nonneg_right hPhi hsneg
      have h2 : Q * (-s) ≤ Q * C := Int.mul_le_mul_of_nonneg_left hns_le_C hQ
      have h3 : P * (-s) ≤ Q * C := Int.le_trans h1 h2
      rw [Int.mul_neg] at h3
      rw [Int.neg_mul, Int.mul_comm C Q]
      omega
    · have h1 : (-P) ≤ C := by omega
      have h2 : (-P) * (-s) ≤ C * (-s) := Int.mul_le_mul_of_nonneg_right h1 hsneg
      have h3 : C * (-s) ≤ C * C := Int.mul_le_mul_of_nonneg_left hns_le_C hC0
      have h4 : C * C ≤ Q * Q :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right hCQ hC0) (Int.mul_le_mul_of_nonneg_left hCQ hQ)
      have h5 : (-P) * (-s) = P * s := Int.neg_mul_neg P s
      omega
