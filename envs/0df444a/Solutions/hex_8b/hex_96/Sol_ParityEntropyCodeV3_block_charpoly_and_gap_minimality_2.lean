-- Prove2me | solution 2 for ParityEntropyCodeV3.block_charpoly_and_gap_minimality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:39:46.420377+00:00
-- url     : https://prove2.me/submissions/555229e2-7256-46c2-b056-72c0ccdeaf3e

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
  have hident : ∀ x : Int,
      (R - 2 * x) * (R - 2 * x) * (q * q) + 4 * (p * p) * x * (R - x) =
        R * R * (q * q) - 4 * (q * q - p * p) * x * (R - x) := by
    intro x; grind
  have hdiff : a * (R - a) - m * (R - m) = (a - m) * ((R - m) - a) := by grind
  have hge : a * (R - a) ≥ m * (R - m) := by
    have hprod : 0 ≤ (a - m) * ((R - m) - a) := Int.mul_nonneg (by omega) (by omega)
    omega
  refine ⟨hident a, hge, ?_, ?_⟩
  · constructor
    · intro heq
      have h0 : (a - m) * ((R - m) - a) = 0 := by omega
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · left; omega
      · right; omega
    · intro hor
      rcases hor with h1 | h2 <;> subst_vars <;> grind
  · rw [hident a, hident m]
    have hmul : 4 * (q * q - p * p) * m * (R - m) ≤ 4 * (q * q - p * p) * a * (R - a) := by
      have : 4 * (q * q - p * p) * (a * (R - a) - m * (R - m)) ≥ 0 :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    omega
