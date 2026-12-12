-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.geomSum_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:28:37.864538+00:00
-- url     : https://prove2.me/submissions/9d723205-5198-4b9c-9085-ec5e76b965c3

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_11.hex_fd.Thm_PEnergyVectorChromaticSharp_int_pow_add
import Theorems.hex_dc.hex_2d.Thm_PEnergyVectorChromaticSharp_int_pow_le_pow
import Theorems.hex_53.hex_a3.Thm_PEnergyVectorChromaticSharp_int_pow_nonneg

open PEnergyVectorChromaticSharp

theorem solution (A s B : Int) (hA : 0 ≤ A) (hs : 0 ≤ s) (hAB : A ≤ B) (k : Nat) :
    ∀ n : Nat, n ≤ k -> A ^ k * geomSum B s n ≤ B ^ k * geomSum A s n
  | 0, _ => by simp only [geomSum, Int.mul_zero]; exact Int.le_refl 0
  | n + 1, hnk => by
      have ih := solution A s B hA hs hAB k n (by omega)
      have hB : 0 ≤ B := Int.le_trans hA hAB
      have hsplit : k = n + (k - n) := by omega
      have hhead : A ^ k * B ^ n ≤ B ^ k * A ^ n := by
        have hkn := int_pow_le_pow hA hAB (k - n)
        have hcoeff : 0 ≤ A ^ n * B ^ n := Int.mul_nonneg (int_pow_nonneg A hA n) (int_pow_nonneg B hB n)
        have hm := Int.mul_le_mul_of_nonneg_left hkn hcoeff
        have eL : A ^ n * B ^ n * A ^ (k - n) = A ^ k * B ^ n := by
          conv => rhs; rw [hsplit, int_pow_add A n (k - n)]
          ac_rfl
        have eR : A ^ n * B ^ n * B ^ (k - n) = B ^ k * A ^ n := by
          conv => rhs; rw [hsplit, int_pow_add B n (k - n)]
          ac_rfl
        rw [← eL, ← eR]; exact hm
      have htail : A ^ k * (s * geomSum B s n) ≤ B ^ k * (s * geomSum A s n) := by
        have hm := Int.mul_le_mul_of_nonneg_left ih hs
        have eL : s * (A ^ k * geomSum B s n) = A ^ k * (s * geomSum B s n) := by ac_rfl
        have eR : s * (B ^ k * geomSum A s n) = B ^ k * (s * geomSum A s n) := by ac_rfl
        rw [← eL, ← eR]; exact hm
      simp only [geomSum, Int.mul_add]
      exact Int.add_le_add hhead htail
