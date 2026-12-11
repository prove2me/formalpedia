-- Prove2me | solution 2 for ParityEntropyCodeV3.add_two_pow_eq_xor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:41:11.841006+00:00
-- url     : https://prove2.me/submissions/9b75bd9a-15a1-4141-aae2-d19eb434ef53

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_43.hex_f8.Thm_ParityEntropyCodeV3_bit_eq_one_iff_testBit
import Theorems.hex_cf.hex_6c.Thm_ParityEntropyCodeV3_bit_eq_zero_iff_testBit
import Theorems.hex_c0.hex_0c.Thm_ParityEntropyCodeV3_shift_add_pow2_low
import Theorems.hex_b4.hex_0a.Thm_ParityEntropyCodeV3_shift_add_pow2_top

open ParityEntropyCodeV3

theorem solution (k x : Nat) (hx : x < 2 ^ k) :
    x + 2 ^ k = x ^^^ (1 <<< k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hlt : j < k
  · have hnot : ¬ (k ≤ j) := by omega
    have hlow : (x + 2 ^ k).testBit j = x.testBit j := by
      have h1 := shift_add_pow2_low k x j hlt
      cases hb : x.testBit j
      · have hx0 := (bit_eq_zero_iff_testBit x j).mpr hb
        exact (bit_eq_zero_iff_testBit (x + 2 ^ k) j).mp (by omega)
      · have hx1 := (bit_eq_one_iff_testBit x j).mpr hb
        exact (bit_eq_one_iff_testBit (x + 2 ^ k) j).mp (by omega)
    simp [hnot, hlow]
  · by_cases heq : j = k
    · subst heq
      have htop : (x + 2 ^ j).testBit j = true :=
        (bit_eq_one_iff_testBit (x + 2 ^ j) j).mp (shift_add_pow2_top j x hx)
      have hx0 : x.testBit j = false := Nat.testBit_lt_two_pow hx
      simp [htop, hx0]
    · have hgt : k + 1 ≤ j := by omega
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hgt
      have hlt_sum : x + 2 ^ k < 2 ^ j := by rw [Nat.pow_succ] at hpow_le; omega
      have hlt_x : x < 2 ^ j := by omega
      have hpos : j - k ≠ 0 := by omega
      have h1f : (1 : Nat).testBit (j - k) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge : 2 ^ (j - k) ≥ 2 := by
          have : j - k = (j - k - 1) + 1 := by omega
          rw [this, Nat.pow_succ]
          have := Nat.pow_pos (a := 2) (n := j - k - 1) (by omega)
          omega
        simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (j - k))]
      simp [Nat.testBit_lt_two_pow hlt_sum, Nat.testBit_lt_two_pow hlt_x, h1f]
