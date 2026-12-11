-- Prove2me | solution 1 for OV80.even_odd_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:16:02.950097+00:00
-- url     : https://prove2.me/submissions/15add9ab-6575-4e24-a2a8-eae6574001b2

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution (n k : Nat) :
    evenBinomSumTo (n + 1) (k + 1) = evenBinomSumTo n (k + 1) + oddBinomSumTo n k ∧
    oddBinomSumTo (n + 1) (k + 1) = oddBinomSumTo n (k + 1) + evenBinomSumTo n k := by
  induction k with
  | zero =>
    simp [evenBinomSumTo, oddBinomSumTo, binom]
    omega
  | succ k ih =>
    have hb : binom (n + 1) (k + 2) = binom n (k + 1) + binom n (k + 2) := rfl
    constructor
    · change evenBinomSumTo (n + 1) (k + 1) + (if (k + 2) % 2 == 0 then binom (n + 1) (k + 2) else 0) =
        (evenBinomSumTo n (k + 1) + (if (k + 2) % 2 == 0 then binom n (k + 2) else 0)) +
        (oddBinomSumTo n k + (if (k + 1) % 2 == 1 then binom n (k + 1) else 0))
      rw [ih.1, hb]
      if h : (k + 2) % 2 = 0 then
        have h1 : ((k + 2) % 2 == 0) = true := by simp [h]
        have h2 : ((k + 1) % 2 == 1) = true := by simp; omega
        rw [h1, h2]; simp; omega
      else
        have h1 : ((k + 2) % 2 == 0) = false := by simp; omega
        have h2 : ((k + 1) % 2 == 1) = false := by simp; omega
        rw [h1, h2]; simp
    · change oddBinomSumTo (n + 1) (k + 1) + (if (k + 2) % 2 == 1 then binom (n + 1) (k + 2) else 0) =
        (oddBinomSumTo n (k + 1) + (if (k + 2) % 2 == 1 then binom n (k + 2) else 0)) +
        (evenBinomSumTo n k + (if (k + 1) % 2 == 0 then binom n (k + 1) else 0))
      rw [ih.2, hb]
      if h : (k + 2) % 2 = 1 then
        have h1 : ((k + 2) % 2 == 1) = true := by simp [h]
        have h2 : ((k + 1) % 2 == 0) = true := by simp; omega
        rw [h1, h2]; simp; omega
      else
        have h1 : ((k + 2) % 2 == 1) = false := by simp; omega
        have h2 : ((k + 1) % 2 == 0) = false := by simp; omega
        rw [h1, h2]; simp
