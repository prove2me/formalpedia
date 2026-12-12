-- Prove2me | solution 1 for Airr_8Q9A9K.famV_div16
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:23:57.683106+00:00
-- url     : https://prove2.me/submissions/00bc55e8-fa97-47da-99c6-ca05befb919e

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_76.hex_cb.Thm_Airr_8Q9A9K_int_pow_emod

open Airr_8Q9A9K

theorem solution (x y z64 : Int) (hy_odd : y % 2 = 1)
    (heq64 : x ^ 3 + y ^ 4 = 64 * z64) : (x + 1) % 16 = 0 := by
  have hmod16 : (x ^ 3 + y ^ 4) % 16 = 0 := by omega
  rw [Int.add_emod, int_pow_emod x 3 16, int_pow_emod y 4 16] at hmod16
  have hy16 : (y % 16) ^ 4 % 16 = 1 := by
    have hy_r : y % 16 = 1 ∨ y % 16 = 3 ∨ y % 16 = 5 ∨ y % 16 = 7 ∨
                y % 16 = 9 ∨ y % 16 = 11 ∨ y % 16 = 13 ∨ y % 16 = 15 := by omega
    rcases hy_r with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  rw [hy16] at hmod16
  have hx_lo : 0 ≤ x % 16 := Int.emod_nonneg x (by decide)
  have hx_hi : x % 16 < 16 := Int.emod_lt_of_pos x (by decide)
  let fx : Fin 16 := ⟨(x % 16).toNat, by omega⟩
  have hfx : (fx.val : Int) = x % 16 := Int.toNat_of_nonneg hx_lo
  have hchk : ∀ r : Fin 16, (r.val ^ 3 + 1) % 16 = 0 → r.val = 15 := by decide
  have hcond : (fx.val ^ 3 + 1) % 16 = 0 := by
    have hcast : ((fx.val ^ 3 + 1 : Nat) : Int) = (x % 16) ^ 3 + 1 := by
      rw [← hfx]; simp only [Int.natCast_add, Int.natCast_pow]; rfl
    omega
  have h15 := hchk fx hcond
  omega
