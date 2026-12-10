-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_13_4_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:42.205759+00:00
-- url     : https://prove2.me/submissions/0b7e93b6-1b92-4a06-aef5-aff9c97d5c2f

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_13_4_5`

Title: Theta shift identity (13.4.5).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 289, eq. (13.4.5).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m+1) 0 q = 0 := by
  classical
  unfold ch13Theta
  simp only [ch13Falling, Finset.range_zero, Finset.prod_empty, mul_one]
  let f : ℤ → ℂ := fun n => (-1 : ℂ) ^ n * q ^ (n * n + (2*m+1)*n)
  change (∑' n : ℤ, f n) = 0
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (-(2*m+1)))
  have he (n : ℤ) : e n = -n + -(2*m+1) := rfl
  have hf (n : ℤ) : f (e n) = -f n := by
    rw [he]
    dsimp [f]
    have hquad : (-n + -(2*m+1)) * (-n + -(2*m+1)) +
        (2*m+1)*(-n + -(2*m+1)) = n*n + (2*m+1)*n := by ring
    have hs (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
      calc
        (-1 : ℂ) ^ (-k) = ((-1 : ℂ)⁻¹) ^ k := by rw [inv_zpow, zpow_neg]
        _ = _ := by norm_num
    have hodd : (-1 : ℂ) ^ (2*m+1 : ℤ) = -1 := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
      norm_num
    rw [hquad, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hs, hs, hodd]
    ring
  have hsum : (∑' n : ℤ, f n) = -(∑' n : ℤ, f n) := by
    calc
      (∑' n : ℤ, f n) = ∑' n : ℤ, f (e n) := (e.tsum_eq f).symm
      _ = ∑' n : ℤ, (-f n) := tsum_congr hf
      _ = _ := tsum_neg
  linear_combination hsum / 2
