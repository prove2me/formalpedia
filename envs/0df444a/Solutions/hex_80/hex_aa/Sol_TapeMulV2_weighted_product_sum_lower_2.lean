-- Prove2me | solution 2 for TapeMulV2.weighted_product_sum_lower
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:49:20.198367+00:00
-- url     : https://prove2.me/submissions/ddc7c19f-007f-49d7-acd5-b0069aadb3a1

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_58.hex_91.Thm_TapeMulV2_nat_amgm_sq

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (α β m k b : Nat) (hkb : m ≤ k * b) :
    4 * α * β * m ≤ (β * k + α * b) * (β * k + α * b) := by
  have hmul : α * β * m ≤ (β * k) * (α * b) := by
    have h1 : (β * k) * (α * b) = α * β * (k * b) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc k, Nat.mul_comm k α, Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_comm β α, Nat.mul_assoc]
    rw [h1]
    exact Nat.mul_le_mul_left (α * β) hkb
  have hamgm := nat_amgm_sq (β * k) (α * b)
  calc 4 * α * β * m = (4 * (α * β)) * m := by rw [Nat.mul_assoc 4 α β]
    _ = 4 * (α * β * m) := Nat.mul_assoc 4 (α * β) m
    _ ≤ 4 * ((β * k) * (α * b)) := Nat.mul_le_mul_left 4 hmul
    _ ≤ (β * k + α * b) * (β * k + α * b) := hamgm
