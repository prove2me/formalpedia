-- Prove2me | solution 1 for ParityEntropyCodeV3.n2_equal_rates_exact_collapse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:10:34.990451+00:00
-- url     : https://prove2.me/submissions/5e37548f-63dd-4d7b-9a79-9485243c0bd4

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (m q p : Int) (hm : 0 < m)
    (hp_abs : 0 ≤ p) (hpq : p < q) :
    let R := 2 * m
    let lamQ := m * (q - p)
    ((R - 2 * m) * (R - 2 * m) * (q * q) + 4 * (p * p) * m * (R - m) = (2 * m * p) * (2 * m * p)) ∧
    (lamQ * lamQ - q * R * lamQ + (q * q - p * p) * m * (R - m) = 0) ∧
    (2 * lamQ ≤ q * R) ∧ (0 < lamQ) := by
  intro R lamQ
  refine ⟨by simp only [R]; ring, by simp only [R, lamQ]; ring, ?_, ?_⟩
  · simp only [R, lamQ]; nlinarith
  · simp only [lamQ]; exact mul_pos hm (by omega)
