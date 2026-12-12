-- Prove2me | solution 2 for WalshScramble.central_binom_sharp31_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:40:09.444598+00:00
-- url     : https://prove2.me/submissions/e9d36b6a-1d8e-4608-8dcd-59292048d00b

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_df.hex_89.Thm_WalshScramble_central_binom_recurrence
import Theorems.hex_0d.hex_39.Thm_WalshScramble_poly_key_31

open WalshScramble

theorem solution (m : Nat) (hm : 3 ≤ m) :
    binom (2 * m) m * binom (2 * m) m * (31 * m + 9) ≤ 10 * 4 ^ (2 * m) := by
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases hr : r < 3
    · have : r = 2 := by omega
      subst this; decide
    · have hih := ih (by omega)
      let A := binom (2 * r) r
      let B := binom (2 * (r + 1)) (r + 1)
      have hrec : (r + 1) * B = 2 * (2 * r + 1) * A := central_binom_recurrence r
      have hsq : ((r + 1) * (r + 1)) * (B * B) = 4 * ((2 * r + 1) * (2 * r + 1)) * (A * A) := by
        have hL : ((r + 1) * (r + 1)) * (B * B) = ((r + 1) * B) * ((r + 1) * B) := by
          calc ((r + 1) * (r + 1)) * (B * B)
              = (r + 1) * ((r + 1) * (B * B)) := Nat.mul_assoc _ _ _
            _ = (r + 1) * (B * ((r + 1) * B)) := by rw [Nat.mul_left_comm (r + 1) B B]
            _ = ((r + 1) * B) * ((r + 1) * B) := (Nat.mul_assoc _ _ _).symm
        have hR : (2 * (2 * r + 1) * A) * (2 * (2 * r + 1) * A) =
                  4 * ((2 * r + 1) * (2 * r + 1)) * (A * A) := by
          let u := 2 * r + 1
          calc (2 * u * A) * (2 * u * A)
              = (2 * u) * (A * (2 * u * A)) := Nat.mul_assoc _ _ _
            _ = (2 * u) * ((2 * u) * (A * A)) := by rw [Nat.mul_left_comm A (2 * u) A]
            _ = ((2 * u) * (2 * u)) * (A * A) := (Nat.mul_assoc _ _ _).symm
            _ = (4 * (u * u)) * (A * A) := by
                congr 1
                calc (2 * u) * (2 * u) = 2 * (u * (2 * u)) := Nat.mul_assoc _ _ _
                  _ = 2 * (2 * (u * u)) := by rw [Nat.mul_left_comm u 2 u]
                  _ = 4 * (u * u) := by rw [← Nat.mul_assoc]
        rw [hL, hrec, hR]
      have hpoly := poly_key_31 r (by omega)
      have hpow : 10 * 4 ^ (2 * (r + 1)) = 16 * (10 * 4 ^ (2 * r)) := by
        have : 2 * (r + 1) = 2 * r + 2 := by omega
        rw [this, Nat.pow_add]
        calc 10 * (4 ^ (2 * r) * 16) = 10 * (16 * 4 ^ (2 * r)) := by rw [Nat.mul_comm (4 ^ (2 * r)) 16]
          _ = 16 * (10 * 4 ^ (2 * r)) := Nat.mul_left_comm 10 16 _
      have hpos : 0 < (r + 1) * (r + 1) * (31 * r + 9) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r)) (by omega)
      have hmain : ((r + 1) * (r + 1) * (31 * r + 9)) * (B * B * (31 * (r + 1) + 9)) ≤
                   ((r + 1) * (r + 1) * (31 * r + 9)) * (10 * 4 ^ (2 * (r + 1))) := by
        have h31 : 31 * (r + 1) + 9 = 31 * r + 40 := by omega
        rw [h31]
        have hstep1 : ((r + 1) * (r + 1) * (31 * r + 9)) * (B * B * (31 * r + 40)) =
                      (((r + 1) * (r + 1)) * (B * B)) * ((31 * r + 9) * (31 * r + 40)) := by
          let p := (r + 1) * (r + 1)
          let q := 31 * r + 9
          let s := B * B
          let t := 31 * r + 40
          calc (p * q) * (s * t) = p * (q * (s * t)) := Nat.mul_assoc _ _ _
            _ = p * (s * (q * t)) := by rw [Nat.mul_left_comm q s t]
            _ = (p * s) * (q * t) := (Nat.mul_assoc _ _ _).symm
        have hstep2 : (4 * ((2 * r + 1) * (2 * r + 1)) * (A * A)) * ((31 * r + 9) * (31 * r + 40)) =
                      (4 * ((2 * r + 1) * (2 * r + 1) * (31 * r + 40))) * (A * A * (31 * r + 9)) := by
          let u := (2 * r + 1) * (2 * r + 1)
          let a2 := A * A
          let q := 31 * r + 9
          let t := 31 * r + 40
          calc (4 * u * a2) * (q * t)
              = (4 * u) * (a2 * (q * t)) := Nat.mul_assoc _ _ _
            _ = (4 * u) * ((a2 * q) * t) := by rw [← Nat.mul_assoc a2 q t]
            _ = (4 * u) * (t * (a2 * q)) := by rw [Nat.mul_comm (a2 * q) t]
            _ = ((4 * u) * t) * (a2 * q) := (Nat.mul_assoc _ _ _).symm
            _ = (4 * (u * t)) * (a2 * q) := by rw [Nat.mul_assoc 4 u t]
        calc ((r + 1) * (r + 1) * (31 * r + 9)) * (B * B * (31 * r + 40))
            = (((r + 1) * (r + 1)) * (B * B)) * ((31 * r + 9) * (31 * r + 40)) := hstep1
          _ = (4 * ((2 * r + 1) * (2 * r + 1)) * (A * A)) * ((31 * r + 9) * (31 * r + 40)) := by rw [hsq]
          _ = (4 * ((2 * r + 1) * (2 * r + 1) * (31 * r + 40))) * (A * A * (31 * r + 9)) := hstep2
          _ ≤ (4 * (4 * ((r + 1) * (r + 1)) * (31 * r + 9))) * (10 * 4 ^ (2 * r)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpoly) hih
          _ = ((r + 1) * (r + 1) * (31 * r + 9)) * (10 * 4 ^ (2 * (r + 1))) := by
              rw [hpow]
              calc (4 * (4 * ((r + 1) * (r + 1)) * (31 * r + 9))) * (10 * 4 ^ (2 * r))
                  = (16 * (((r + 1) * (r + 1)) * (31 * r + 9))) * (10 * 4 ^ (2 * r)) := by
                    rw [Nat.mul_assoc 4 ((r + 1) * (r + 1)) (31 * r + 9), ← Nat.mul_assoc 4 4]
                _ = (((r + 1) * (r + 1)) * (31 * r + 9)) * (16 * (10 * 4 ^ (2 * r))) := by
                    rw [Nat.mul_comm 16, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left hmain hpos
