-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.chord_cross_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:28:54.39408+00:00
-- url     : https://prove2.me/submissions/523480a1-4bdc-42dc-a00a-af4dac83aaea

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_cc.hex_f8.Thm_PEnergyVectorChromaticSharp_geomSum_mul_sub
import Theorems.hex_be.hex_1f.Thm_PEnergyVectorChromaticSharp_geomSum_pow_le
import Theorems.hex_78.hex_20.Thm_PEnergyVectorChromaticSharp_geomSum_sub_rev

open PEnergyVectorChromaticSharp

theorem solution (a k : Nat) (hk : a ≤ k) (A s B : Int)
    (hA : 0 ≤ A) (hAs : A ≤ s) (hsB : s ≤ B) :
    A ^ k * (s - A) * (B ^ a - s ^ a) ≤ B ^ k * (B - s) * (s ^ a - A ^ a) := by
  have hs : 0 ≤ s := Int.le_trans hA hAs
  have hAB : A ≤ B := Int.le_trans hAs hsB
  have hgs := geomSum_pow_le A s B hA hs hAB k a hk
  have hfac : 0 ≤ (s - A) * (B - s) := Int.mul_nonneg (Int.sub_nonneg.mpr hAs) (Int.sub_nonneg.mpr hsB)
  have hm := Int.mul_le_mul_of_nonneg_left hgs hfac
  have eL : (s - A) * (B - s) * (A ^ k * geomSum B s a) = A ^ k * (s - A) * (B ^ a - s ^ a) := by
    rw [← geomSum_mul_sub B s a]; ac_rfl
  have eR : (s - A) * (B - s) * (B ^ k * geomSum A s a) = B ^ k * (B - s) * (s ^ a - A ^ a) := by
    rw [← geomSum_sub_rev A s a]; ac_rfl
  rw [← eL, ← eR]; exact hm
