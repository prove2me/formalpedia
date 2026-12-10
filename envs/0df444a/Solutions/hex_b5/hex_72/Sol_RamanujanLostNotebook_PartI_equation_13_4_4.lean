-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_13_4_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:39.781269+00:00
-- url     : https://prove2.me/submissions/b3b06db5-1532-4575-ac83-8bcb5181b684

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_13_4_4`

Title: Theta shift identity (13.4.4).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 289, eq. (13.4.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m) 0 q = (-1 : ℂ)^m * q^(-m*m) * ch13Theta 0 0 q := by
  classical
  have hs : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
    calc
      (-1 : ℂ) ^ (-m) = ((-1 : ℂ)⁻¹) ^ m := by rw [inv_zpow, zpow_neg]
      _ = _ := by norm_num
  unfold ch13Theta
  simp only [ch13Falling, Finset.range_zero, Finset.prod_empty, mul_one]
  rw [mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  calc
    (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * n + 2 * m * n)) =
        ∑' n : ℤ, (-1 : ℂ) ^ (n + -m) *
          q ^ ((n + -m) * (n + -m) + 2 * m * (n + -m)) := by
      exact ((Equiv.addRight (-m)).tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro n
      have he : (n + -m) * (n + -m) + 2 * m * (n + -m) =
          -m * m + (n * n + 0 * n) := by ring
      rw [he, zpow_add₀ hq0, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hs]
      ring
