-- Prove2me | solution 2 for WalshScramble.walsh_union_beats_half_from_k7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:41:11.084057+00:00
-- url     : https://prove2.me/submissions/96d69c16-a29b-40cc-abca-fed4d07e82b4

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_f6.hex_fa.Thm_WalshScramble_central_binom_lower_bound
import Theorems.hex_92.hex_f5.Thm_WalshScramble_central_binom_sharp31_bound
import Theorems.hex_78.hex_12.Thm_WalshScramble_walsh_k_dom_pow

open WalshScramble

theorem solution (k : Nat) (hk : 7 ≤ k) :
    k * binom (2 ^ k) (2 ^ (k - 1)) < 2 ^ (2 ^ k - 1) := by
  let m := 2 ^ (k - 1)
  have h2m : 2 * m = 2 ^ k := by
    have hke : k = (k - 1) + 1 := by omega
    calc 2 * m = 2 ^ (k - 1) * 2 := Nat.mul_comm 2 m
      _ = 2 ^ ((k - 1) + 1) := (Nat.pow_succ 2 (k - 1)).symm
      _ = 2 ^ k := by rw [← hke]
  have hm3 : 3 ≤ m := by
    have : 2 ^ 6 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcb := central_binom_sharp31_bound m hm3
  have hdom := walsh_k_dom_pow k hk
  have hposC : 0 < binom (2 * m) m := by
    have hlow := central_binom_lower_bound m (Nat.two_pow_pos (k - 1))
    have h2pos : 0 < 2 ^ (2 * m) := Nat.two_pow_pos (2 * m)
    cases hc : binom (2 * m) m with
    | zero => rw [hc, Nat.mul_zero] at hlow; omega
    | succ _ => exact Nat.succ_pos _
  have hsq_lt : (k * binom (2 * m) m) * (k * binom (2 * m) m) <
                2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1) := by
    have h4eq : 40 * (2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1)) = 10 * 4 ^ (2 * m) := by
      have hge1 : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have hsum : (2 ^ k - 1) + (2 ^ k - 1) + 2 = 2 * (2 * m) := by omega
      have h4 : 4 ^ (2 * m) = 2 ^ (2 * (2 * m)) := by
        have : (4 : Nat) = 2 ^ 2 := rfl
        rw [this, ← Nat.pow_mul]
      have h4sq : 4 * (2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1)) = 4 ^ (2 * m) := by
        rw [h4, ← hsum, Nat.pow_add, Nat.pow_add]
        have : 2 ^ 2 = 4 := rfl
        rw [this, Nat.mul_comm _ 4]
      calc 40 * (2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1))
          = (10 * 4) * (2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1)) := rfl
        _ = 10 * (4 * (2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1))) := Nat.mul_assoc 10 4 _
        _ = 10 * 4 ^ (2 * m) := by rw [h4sq]
    have hmul : 40 * ((k * binom (2 * m) m) * (k * binom (2 * m) m)) <
                40 * (2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1)) := by
      rw [h4eq]
      have hre : 40 * ((k * binom (2 * m) m) * (k * binom (2 * m) m)) =
                 (binom (2 * m) m * binom (2 * m) m) * (40 * (k * k)) := by
        let B := binom (2 * m) m
        calc 40 * ((k * B) * (k * B))
            = 40 * ((k * k) * (B * B)) := by
              congr 1
              calc (k * B) * (k * B) = k * (B * (k * B)) := Nat.mul_assoc _ _ _
                _ = k * (k * (B * B)) := by rw [Nat.mul_left_comm B k B]
                _ = (k * k) * (B * B) := (Nat.mul_assoc _ _ _).symm
          _ = (40 * (k * k)) * (B * B) := (Nat.mul_assoc _ _ _).symm
          _ = (B * B) * (40 * (k * k)) := Nat.mul_comm _ _
      rw [hre]
      have hpos2 : 0 < binom (2 * m) m * binom (2 * m) m := Nat.mul_pos hposC hposC
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hdom hpos2) hcb
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hlt_m : k * binom (2 * m) m < 2 ^ (2 ^ k - 1) := by
    rcases Nat.lt_or_ge (k * binom (2 * m) m) (2 ^ (2 ^ k - 1)) with hlt | hge
    · exact hlt
    · have hge2 : 2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1) ≤ (k * binom (2 * m) m) * (k * binom (2 * m) m) :=
        Nat.mul_le_mul hge hge
      omega
  rwa [h2m] at hlt_m
