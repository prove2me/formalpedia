-- Prove2me | solution 2 for CernyMarkovCore.ratchet_noncritical_poisson_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:40:30.504582+00:00
-- url     : https://prove2.me/submissions/6be3a21f-9fbf-46f6-b526-7f65fa23b712

import Mathlib.Tactic
import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (p q n k Rn Rprev Rcurr Rnext R1 : Int)
    (h1 : p * Rcurr = q * Rprev)
    (h2 : p * Rnext = q * Rcurr)
    (hb : p * R1 = q) :
    let Q := p + q
    let D := p - q
    let U := fun j Rj => D * Q * j - q * Q * (Rj - Rn)
    U 0 Rn = 0 ∧
    Q * U k Rcurr = D * D * Q + p * U (k - 1) Rnext + q * U (k + 1) Rprev ∧
    Q * U (n - 1) 1 = D * D * Q + p * U (n - 2) R1 + q * U (n - 1) 1 := by
  intro Q D U
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Q, D, U]
  · ring
  · linear_combination ((p+q)*q) * h2 - ((p+q)*q) * h1
  · linear_combination ((p-q+0)*0 + q*(p+q)) * hb
