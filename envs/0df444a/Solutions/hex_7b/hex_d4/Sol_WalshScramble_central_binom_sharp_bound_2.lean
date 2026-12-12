-- Prove2me | solution 2 for WalshScramble.central_binom_sharp_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:39:41.484294+00:00
-- url     : https://prove2.me/submissions/1020cad5-3086-411c-a7a0-18cb909ce9c8

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_df.hex_89.Thm_WalshScramble_central_binom_recurrence
import Theorems.hex_62.hex_79.Thm_WalshScramble_poly_key_eq

open WalshScramble

theorem solution (m : Nat) :
    binom (2 * m) m * binom (2 * m) m * (3 * m + 1) ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => decide
  | succ r ih =>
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
    have hpoly : (2 * r + 1) * (2 * r + 1) * (3 * r + 4) ≤ 4 * ((r + 1) * (r + 1)) * (3 * r + 1) := by
      have hp := poly_key_eq r
      omega
    have hpow : 4 ^ (2 * (r + 1)) = 16 * 4 ^ (2 * r) := by
      have : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [this, Nat.pow_add]
      exact Nat.mul_comm _ _
    have hpos : 0 < (r + 1) * (r + 1) * (3 * r + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r)) (by omega)
    have hmain : ((r + 1) * (r + 1) * (3 * r + 1)) * (B * B * (3 * (r + 1) + 1)) ≤
                 ((r + 1) * (r + 1) * (3 * r + 1)) * 4 ^ (2 * (r + 1)) := by
      have h3r : 3 * (r + 1) + 1 = 3 * r + 4 := by omega
      rw [h3r]
      have hstep1 : ((r + 1) * (r + 1) * (3 * r + 1)) * (B * B * (3 * r + 4)) =
                    (((r + 1) * (r + 1)) * (B * B)) * ((3 * r + 1) * (3 * r + 4)) := by
        let p := (r + 1) * (r + 1)
        let q := 3 * r + 1
        let s := B * B
        let t := 3 * r + 4
        calc (p * q) * (s * t) = p * (q * (s * t)) := Nat.mul_assoc _ _ _
          _ = p * (s * (q * t)) := by rw [Nat.mul_left_comm q s t]
          _ = (p * s) * (q * t) := (Nat.mul_assoc _ _ _).symm
      have hstep2 : (4 * ((2 * r + 1) * (2 * r + 1)) * (A * A)) * ((3 * r + 1) * (3 * r + 4)) =
                    (4 * ((2 * r + 1) * (2 * r + 1) * (3 * r + 4))) * (A * A * (3 * r + 1)) := by
        let u := (2 * r + 1) * (2 * r + 1)
        let a2 := A * A
        let q := 3 * r + 1
        let t := 3 * r + 4
        calc (4 * u * a2) * (q * t)
            = (4 * u) * (a2 * (q * t)) := Nat.mul_assoc _ _ _
          _ = (4 * u) * ((a2 * q) * t) := by rw [← Nat.mul_assoc a2 q t]
          _ = (4 * u) * (t * (a2 * q)) := by rw [Nat.mul_comm (a2 * q) t]
          _ = ((4 * u) * t) * (a2 * q) := (Nat.mul_assoc _ _ _).symm
          _ = (4 * (u * t)) * (a2 * q) := by rw [Nat.mul_assoc 4 u t]
      calc ((r + 1) * (r + 1) * (3 * r + 1)) * (B * B * (3 * r + 4))
          = (((r + 1) * (r + 1)) * (B * B)) * ((3 * r + 1) * (3 * r + 4)) := hstep1
        _ = (4 * ((2 * r + 1) * (2 * r + 1)) * (A * A)) * ((3 * r + 1) * (3 * r + 4)) := by rw [hsq]
        _ = (4 * ((2 * r + 1) * (2 * r + 1) * (3 * r + 4))) * (A * A * (3 * r + 1)) := hstep2
        _ ≤ (4 * (4 * ((r + 1) * (r + 1)) * (3 * r + 1))) * 4 ^ (2 * r) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpoly) ih
        _ = ((r + 1) * (r + 1) * (3 * r + 1)) * 4 ^ (2 * (r + 1)) := by
            rw [hpow]
            calc (4 * (4 * ((r + 1) * (r + 1)) * (3 * r + 1))) * 4 ^ (2 * r)
                = (16 * (((r + 1) * (r + 1)) * (3 * r + 1))) * 4 ^ (2 * r) := by
                  rw [Nat.mul_assoc 4 ((r + 1) * (r + 1)) (3 * r + 1), ← Nat.mul_assoc 4 4]
              _ = (((r + 1) * (r + 1)) * (3 * r + 1)) * (16 * 4 ^ (2 * r)) := by
                  rw [Nat.mul_comm 16, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hmain hpos
