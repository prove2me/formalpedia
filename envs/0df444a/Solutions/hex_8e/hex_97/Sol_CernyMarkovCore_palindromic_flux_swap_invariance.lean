-- Prove2me | solution 1 for CernyMarkovCore.palindromic_flux_swap_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:38:01.727294+00:00
-- url     : https://prove2.me/submissions/95ab0fad-630a-45b7-a4e8-8aaa21566672

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE
import Theorems.hex_22.hex_5d.Thm_CernyMarkovCore_adjacent_swap_invariance_identity

open CernyMarkovCore

theorem solution (n m x k p q : Int) :
    let Q := p + q
    let term := fun (r ar Mr : Int) =>
      if ar = 1 then
        (p * (n - r) + q * (m - 1 - Mr)) * (p * (r + 1) + q * (1 + Mr)) * Q
      else
        p * (p * (n - r) + q * (m - Mr)) * (p * (r + 1) + q * (1 + Mr))
    term x 0 k + term (x + 1) 1 k = term x 1 k + term (x + 1) 0 (k + 1) := by
  dsimp only
  simp only [ite_true, show (0 : Int) ≠ 1 by omega, ite_false]
  have h1 : p * (n - (x + 1)) + q * (m - 1 - k) = (p * (n - x) + q * (m - 1 - k)) - p := by
    have : n - (x + 1) = (n - x) - 1 := by omega
    rw [this, Int.mul_sub, Int.mul_one]; omega
  have h2 : p * (n - x) + q * (m - k) = (p * (n - x) + q * (m - 1 - k)) + q := by
    have : m - k = (m - 1 - k) + 1 := by omega
    rw [this, Int.mul_add, Int.mul_one]; omega
  have h3 : p * (x + 1 + 1) + q * (1 + k) = (p * (x + 1) + q * (1 + k)) + p := by
    rw [Int.mul_add, Int.mul_one]; omega
  have h4 : p * (x + 1 + 1) + q * (1 + (k + 1)) = (p * (x + 1) + q * (1 + k)) + (p + q) := by
    have a1 : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [a1, Int.mul_add p (x + 1) 1, Int.mul_one p, Int.mul_add q (1 + k) 1, Int.mul_one q]
    omega
  have h5 : p * (n - (x + 1)) + q * (m - (k + 1)) = (p * (n - x) + q * (m - 1 - k)) - p := by
    have a1 : n - (x + 1) = (n - x) - 1 := by omega
    have a2 : m - (k + 1) = m - 1 - k := by omega
    rw [a1, a2, Int.mul_sub, Int.mul_one]; omega
  rw [h1, h2, h3, h4, h5]
  have hswap := adjacent_swap_invariance_identity
      (p * (n - x) + q * (m - 1 - k))
      (p * (x + 1) + q * (1 + k)) p q
  dsimp only at hswap
  omega
