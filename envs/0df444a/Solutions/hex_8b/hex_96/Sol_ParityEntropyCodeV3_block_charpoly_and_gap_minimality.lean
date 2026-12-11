-- Prove2me | solution 1 for ParityEntropyCodeV3.block_charpoly_and_gap_minimality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:17:48.588217+00:00
-- url     : https://prove2.me/submissions/51f0d2a7-85a8-4129-8134-11e960519b2c

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3
theorem solution (R m a q p : Int)
    (hm_lo : m ≤ a) (hm_hi : a ≤ R - m) (hpq : p * p < q * q) :
    ((R - 2 * a) * (R - 2 * a) * (q * q) + 4 * (p * p) * a * (R - a) =
        R * R * (q * q) - 4 * (q * q - p * p) * a * (R - a)) ∧
    (a * (R - a) ≥ m * (R - m)) ∧
    (a * (R - a) = m * (R - m) ↔ (a = m ∨ a = R - m)) ∧
    ((R - 2 * a) * (R - 2 * a) * (q * q) + 4 * (p * p) * a * (R - a) ≤
        (R - 2 * m) * (R - 2 * m) * (q * q) + 4 * (p * p) * m * (R - m)) := by
  have key : a * (R - a) - m * (R - m) = (a - m) * (R - m - a) := by ring
  have h1 : 0 ≤ (a - m) * (R - m - a) := mul_nonneg (by linarith) (by linarith)
  have h2 : a * (R - a) ≥ m * (R - m) := by linarith
  refine ⟨by ring, h2, ?_, ?_⟩
  · constructor
    · intro h
      have : (a - m) * (R - m - a) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> subst h <;> ring
  · have e1 : (R - 2 * a) * (R - 2 * a) * (q * q) + 4 * (p * p) * a * (R - a) =
        R * R * (q * q) - 4 * (q * q - p * p) * (a * (R - a)) := by ring
    have e2 : (R - 2 * m) * (R - 2 * m) * (q * q) + 4 * (p * p) * m * (R - m) =
        R * R * (q * q) - 4 * (q * q - p * p) * (m * (R - m)) := by ring
    rw [e1, e2]
    have : 0 < q * q - p * p := by linarith
    nlinarith
