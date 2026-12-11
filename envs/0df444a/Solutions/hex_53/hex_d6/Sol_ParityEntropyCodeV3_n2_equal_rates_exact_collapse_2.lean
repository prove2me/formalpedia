-- Prove2me | solution 2 for ParityEntropyCodeV3.n2_equal_rates_exact_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:40:19.967235+00:00
-- url     : https://prove2.me/submissions/a366f4e4-a6a8-4e26-bf8b-8af1ce4d2c32

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (m q p : Int) (hm : 0 < m)
    (hp_abs : 0 ≤ p) (hpq : p < q) :
    let R := 2 * m
    let lamQ := m * (q - p)
    ((R - 2 * m) * (R - 2 * m) * (q * q) + 4 * (p * p) * m * (R - m) = (2 * m * p) * (2 * m * p)) ∧
    (lamQ * lamQ - q * R * lamQ + (q * q - p * p) * m * (R - m) = 0) ∧
    (2 * lamQ ≤ q * R) ∧ (0 < lamQ) := by
  refine ⟨by grind, by grind, ?_, Int.mul_pos hm (by omega)⟩
  have : 0 ≤ 2 * m * p := Int.mul_nonneg (by omega) hp_abs
  grind
