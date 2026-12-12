-- Prove2me | solution 1 for CernyMarkovCore.master_formula_reverse_pole_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:38:29.690534+00:00
-- url     : https://prove2.me/submissions/0068d0eb-271e-4c3b-b163-dab18dc57f18

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n p Q : Int) :
    masterPoly6 1 (n - 2) p Q
    = p * (6 * (n - 2) * Q * Q + 3 * (binom2x2 (n - 1) + 2) * p * Q + binom3x6 n * p * p) := by
  dsimp only [masterPoly6, binom3x6, binom2x2]
  have h0 : ((1 : Int) + 1) * (1 + 1 - 1) * (1 + 1 - 2) = 0 := rfl
  have h1 : (1 : Int) * (1 - 1) + (n - 2) * (1 * 1 + 1) = 2 * (n - 2) := by omega
  have h2 : n - 2 + 2 = n := by omega
  have h3 : (1 : Int) * ((n - 2) * (n - 2) + 2 * (n - 2) + 2) - (n - 2)
      = (n - 1) * (n - 1 - 1) + 2 := by
    have a1 : n - 1 - 1 = n - 2 := by omega
    rw [a1]
    have a2 : (n - 1) * (n - 2) = (n - 2) * (n - 2) + (n - 2) := by
      calc (n - 1) * (n - 2) = ((n - 2) + 1) * (n - 2) := by
            have : n - 1 = (n - 2) + 1 := by omega
            rw [this]
        _ = (n - 2) * (n - 2) + (n - 2) := by rw [Int.add_mul, Int.one_mul]
    omega
  rw [h0, h1, h2, h3]
  simp only [Int.zero_mul, Int.zero_add]
  have e1 : 3 * (2 * (n - 2)) * p * Q * Q = p * (6 * (n - 2) * Q * Q) := by
    have : 3 * (2 * (n - 2)) = 6 * (n - 2) := by rw [← Int.mul_assoc]; rfl
    rw [this, Int.mul_comm (6 * (n - 2)) p]
    simp only [Int.mul_assoc]
  have e2 : 3 * ((n - 1) * (n - 1 - 1) + 2) * p * p * Q
      = p * (3 * ((n - 1) * (n - 1 - 1) + 2) * p * Q) := by
    generalize 3 * ((n - 1) * (n - 1 - 1) + 2) = A
    calc A * p * p * Q = (p * (A * p)) * Q := by rw [Int.mul_comm (A * p) p]
      _ = p * (A * p * Q) := Int.mul_assoc p (A * p) Q
  have e3 : n * (n - 1) * (n - 2) * p * p * p = p * (n * (n - 1) * (n - 2) * p * p) := by
    generalize n * (n - 1) * (n - 2) = B
    calc B * p * p * p = (p * (B * p)) * p := by rw [Int.mul_comm (B * p) p]
      _ = p * (B * p * p) := Int.mul_assoc p (B * p) p
  rw [e1, e2, e3, ← Int.mul_add, ← Int.mul_add]
