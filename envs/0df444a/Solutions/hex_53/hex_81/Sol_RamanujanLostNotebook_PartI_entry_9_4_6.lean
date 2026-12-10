-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_4_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T23:08:14.101813+00:00
-- url     : https://prove2.me/submissions/92028a2b-3e8b-4fa1-9848-ac306d5c3030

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
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_4_6`

Title: Even part of the parameter pentagonal series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.6, p. 234, eq. (9.4.10).
Follows from: `entry_9_5_1 (q^2) (a^2/q)` for `q ≠ 0` (the even-index summands
`ch09GTerm q a (2*n)` are its right-hand summands); the case `q = 0` is direct.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a ^ 2 * q ^ (4 * k + 1) ≠ 0) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ (4 * n))) * (q ^ ((2 * n) * n))) / (qPoch ((-(a ^ 2)) * q) (q ^ 4) (n + 1)))) ∧
    Summable (ch09GTerm q a) ∧
    Summable (ch09GTerm q (-a)) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ (4 * n))) * (q ^ ((2 * n) * n))) / (qPoch ((-(a ^ 2)) * q) (q ^ 4) (n + 1)))) = (((ch09G q a) + (ch09G q (-a))) / 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hL0 : (fun n : ℕ =>
        (((((-1 : ℂ) ^ n) * (a ^ (4 * n))) * ((0 : ℂ) ^ ((2 * n) * n))) /
          (qPoch ((-(a ^ 2)) * 0) (0 ^ 4) (n + 1)))) =
        fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst hn
        simp [qPoch]
      · have hm : (2 * n) * n ≠ 0 := by
          have hpos : 0 < (2 * n) * n := by nlinarith [Nat.pos_of_ne_zero hn]
          omega
        simp [qPoch, hn, zero_pow hm]
    have hg (b : ℂ) : ch09G 0 b = 1 := by
      unfold ch09G
      rw [tsum_eq_single 0 (fun n hn => ?_)]
      · simp [ch09GTerm]
      · unfold ch09GTerm
        have hm : n * (3 * n + 1) / 2 ≠ 0 := by
          have hpos : 0 < n * (3 * n + 1) / 2 := by
            apply Nat.div_pos
            · nlinarith [Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)]
            · norm_num
          omega
        rw [zero_pow hm]
        ring
    refine ⟨?_, ch09GTerm_summable 0 a (by simp), ch09GTerm_summable 0 (-a) (by simp), ?_⟩
    · rw [hL0]
      have hshift : Summable (fun n : ℕ => (if n + 1 = 0 then (1 : ℂ) else 0)) := by
        simpa using (summable_zero : Summable (fun _ : ℕ => (0 : ℂ)))
      exact (summable_nat_add_iff 1).mp hshift
    · rw [hL0, tsum_eq_single 0 (fun n hn => by simp [hn])]
      rw [hg a, hg (-a)]
      norm_num
  · have hq2 : ‖q^2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hdenA : ∀ k : ℕ, 1 + (a^2/q) * (q^2)^(2*k+1) ≠ 0 := by
      intro k
      have h := hden k
      have hf : (a^2/q) * (q^2)^(2*k+1) = a^2 * q^(4*k+1) := by
        rw [show (q^2)^(2*k+1) = q^(2*(2*k+1)) by rw [← pow_mul]]
        rw [show (a^2/q) * q^(2*(2*k+1)) = a^2 * (q^(2*(2*k+1)) / q) by ring]
        rw [show q^(2*(2*k+1)) / q = q^(4*k+1) by
              field_simp [hq0]
              rw [← pow_succ']
              congr 1
              ring]
      rw [hf]
      exact h
    obtain ⟨hsl, hsr, hs⟩ := entry_9_5_1 (q^2) (a^2/q) hq2 hdenA
    have hleft (n : ℕ) : ((-1 : ℂ)^n * (a^2/q)^(2*n) * (q^2)^(n*(n+1)) /
        qPoch (-((a^2/q)) * q^2) ((q^2)^2) (n+1)) =
        (((((-1 : ℂ)^n * (a ^ (4 * n))) * (q ^ ((2 * n) * n))) /
          qPoch ((-(a ^ 2)) * q) (q ^ 4) (n + 1))) := by
      have hden' : qPoch (-(a^2) * q) (q^4) (n+1) ≠ 0 := qPoch_shift_ne_zero' q a (n+1) hden
      rw [show -((a^2/q)) * q^2 = -(a^2) * q by field_simp [hq0]]
      rw [show (q^2)^2 = q^4 by ring]
      rw [show (a^2/q)^(2*n) = a^(4*n) / q^(2*n) by
            rw [div_pow, ← pow_mul, show 2*(2*n) = 4*n by ring]]
      rw [show (q^2)^(n*(n+1)) = q^(2*(n*(n+1))) by rw [← pow_mul]]
      rw [show (-1 : ℂ)^n * (a^(4*n) / q^(2*n)) * q^(2*(n*(n+1))) =
          (((-1 : ℂ)^n * a^(4*n)) * (q^(2*(n*(n+1))) / q^(2*n))) by ring]
      rw [show q^(2*(n*(n+1))) / q^(2*n) = q^((2*n)*n) by
            field_simp [pow_ne_zero n hq0]
            rw [← pow_add]
            congr 1
            ring]
    have hright (n : ℕ) : ((a^2/q)^(3*n) * (q^2)^(3*n*n+2*n) *
        (1 - (a^2/q) * (q^2)^(2*n+1))) = ch09GTerm q a (2*n) := by
      rw [ch09GTerm_even]
      rw [show (a^2/q)^(3*n) = a^(6*n) / q^(3*n) by
            rw [div_pow, ← pow_mul, show 2*(3*n) = 6*n by ring]]
      rw [show (q^2)^(3*n*n+2*n) = q^(2*(3*n*n+2*n)) by rw [← pow_mul]]
      have hf : (a^2/q) * (q^2)^(2*n+1) = a^2 * q^(4*n+1) := by
        rw [show (q^2)^(2*n+1) = q^(2*(2*n+1)) by rw [← pow_mul]]
        rw [show (a^2/q) * q^(2*(2*n+1)) = a^2 * (q^(2*(2*n+1)) / q) by ring]
        rw [show q^(2*(2*n+1)) / q = q^(4*n+1) by
              field_simp [hq0]
              rw [← pow_succ']
              congr 1
              ring]
      rw [hf]
      rw [show (a^(6*n) / q^(3*n)) * q^(2*(3*n*n+2*n)) * (1 - a^2 * q^(4*n+1)) =
          (a^(6*n) * (q^(2*(3*n*n+2*n)) / q^(3*n))) * (1 - a^2 * q^(4*n+1)) by ring]
      rw [show q^(2*(3*n*n+2*n)) / q^(3*n) = q^(6*n^2+n) by
            field_simp [pow_ne_zero n hq0]
            rw [← pow_add]
            congr 1
            ring]
    refine ⟨?_, ch09GTerm_summable q a hq, ch09GTerm_summable q (-a) hq, ?_⟩
    · exact hsl.congr hleft
    · rw [ch09G_even q a hq]
      rw [← tsum_congr hleft, hs]
      exact tsum_congr hright
