-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_4_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T23:08:11.59846+00:00
-- url     : https://prove2.me/submissions/d7afefc3-cfbd-4f88-aea0-0bf664f1c01f

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_e5.hex_c1.Def_RNotes_P2M_PartI_entry_9_4_5_aux
import Theorems.hex_6b.hex_c9.Thm_RamanujanLostNotebook_PartI_entry_9_5_1
import Definitions.hex_a5.hex_6f.Def_RNotes_PartI_Chapter09_Entry_9_5_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_4_5`

Title: Odd part of the parameter pentagonal series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.5, p. 234, eq. (9.4.7).
Follows from: `entry_9_5_1 (q^2) (a^2*q)`, whose summands are exactly the odd-index
summands `ch09GTerm q a (2*n+1)`, up to the factor `a^3*q^2` (proved in `entry_9_4_5_aux`).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a ^ 2 * q ^ (4 * k + 3) ≠ 0) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ ((4 * n) + 3))) * (q ^ (2 * ((n + 1) ^ 2)))) / (qPoch ((-(a ^ 2)) * (q ^ 3)) (q ^ 4) (n + 1)))) ∧
    Summable (ch09GTerm q a) ∧
    Summable (ch09GTerm q (-a)) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ ((4 * n) + 3))) * (q ^ (2 * ((n + 1) ^ 2)))) / (qPoch ((-(a ^ 2)) * (q ^ 3)) (q ^ 4) (n + 1)))) = (((ch09G q a) - (ch09G q (-a))) / 2) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hdenA : ∀ k : ℕ, 1 + (a^2*q) * (q^2)^(2*k+1) ≠ 0 := by
    intro k
    have h := hden k
    have hf : (a^2*q) * (q^2)^(2*k+1) = a^2 * q^(4*k+3) := by
      rw [← pow_mul, show 2*(2*k+1) = 4*k+2 by ring]
      rw [show a^2 * q * q^(4*k+2) = a^2 * (q * q^(4*k+2)) by ring]
      rw [show q * q^(4*k+2) = q^(4*k+3) by
            rw [show (4:ℕ)*k+3 = 4*k+2+1 by ring, pow_succ]
            ring]
    rw [hf]
    exact h
  obtain ⟨hsl, hsr, hs⟩ := entry_9_5_1 (q^2) (a^2*q) hq2 hdenA
  have hleft (n : ℕ) : a^3 * q^2 *
      (((((-1 : ℂ) ^ n) * ((a^2*q) ^ (2 * n))) * (q^2) ^ (n * (n + 1))) /
        (qPoch ((-(a^2*q)) * (q^2)) ((q^2) ^ 2) (n + 1))) =
      (((((-1 : ℂ) ^ n) * (a ^ ((4 * n) + 3))) * (q ^ (2 * ((n + 1) ^ 2)))) /
        (qPoch ((-(a ^ 2)) * (q ^ 3)) (q ^ 4) (n + 1))) := by
    have hden' : qPoch (-(a^2) * q^3) (q^4) (n+1) ≠ 0 := qPoch_shift_ne_zero q a (n+1) hden
    rw [show -((a^2*q)) * q^2 = -(a^2) * q^3 by ring, show (q^2)^2 = q^4 by ring]
    rw [show ((a^2*q)^(2*n)) = a^(4*n) * q^(2*n) by
          rw [mul_pow, ← pow_mul, show 2*(2*n) = 4*n by ring]]
    rw [show (q^2)^(n*(n+1)) = q^(2*(n*(n+1))) by rw [← pow_mul]]
    field_simp [hden']
    rw [show a^3 * q^2 * a^(4*n) * q^(2*n) * q^(2*(n*(n+1))) =
        (a^3 * a^(4*n)) * (q^2 * q^(2*n) * q^(2*(n*(n+1)))) by ring]
    rw [show a^3 * a^(4*n) = a^(4*n+3) by
          rw [show 4*n+3 = 3 + 4*n by ring, ← pow_add]]
    rw [show q^2 * q^(2*n) * q^(2*(n*(n+1))) = q^(2*((n+1)^2)) by
          rw [← pow_add, ← pow_add]
          congr 1
          ring]
  have hright (n : ℕ) : a^3 * q^2 *
      ((((a^2*q) ^ (3 * n)) * ((q^2) ^ (((3 * n) * n) + (2 * n)))) *
        (1 - ((a^2*q) * ((q^2) ^ ((2 * n) + 1))))) = ch09GTerm q a (2*n+1) := by
    rw [ch09GTerm_odd]
    rw [show ((a^2*q)^(3*n)) = a^(6*n) * q^(3*n) by
          rw [mul_pow, ← pow_mul, show 2*(3*n) = 6*n by ring]]
    rw [show (q^2)^(3*n*n+2*n) = q^(2*(3*n*n+2*n)) by rw [← pow_mul]]
    have hf : (a^2*q) * (q^2)^(2*n+1) = a^2 * q^(4*n+3) := by
      rw [← pow_mul, show 2*(2*n+1) = 4*n+2 by ring]
      rw [show a^2 * q * q^(4*n+2) = a^2 * (q * q^(4*n+2)) by ring]
      rw [show q * q^(4*n+2) = q^(4*n+3) by
            rw [show (4:ℕ)*n+3 = 4*n+2+1 by ring, pow_succ]
            ring]
    rw [hf]
    rw [show a^3 * q^2 * (a^(6*n) * q^(3*n) * q^(2*(3*n*n+2*n)) * (1 - a^2*q^(4*n+3))) =
        (a^3 * a^(6*n)) * (q^2 * q^(3*n) * q^(2*(3*n*n+2*n))) * (1 - a^2*q^(4*n+3)) by ring]
    rw [show a^3 * a^(6*n) = a^(6*n+3) by
          rw [show 6*n+3 = 3 + 6*n by ring, ← pow_add]]
    rw [show q^2 * q^(3*n) * q^(2*(3*n*n+2*n)) = q^(6*n^2+7*n+2) by
          rw [← pow_add, ← pow_add]
          congr 1
          ring]
  refine ⟨?_, ch09GTerm_summable q a hq, ch09GTerm_summable q (-a) hq, ?_⟩
  · have h := hsl.mul_left (a^3 * q^2)
    exact h.congr (fun n => hleft n)
  · rw [ch09G_odd q a hq]
    rw [tsum_congr (fun n => (hleft n).symm)]
    rw [tsum_mul_left]
    rw [hs]
    rw [← tsum_mul_left]
    exact tsum_congr hright
