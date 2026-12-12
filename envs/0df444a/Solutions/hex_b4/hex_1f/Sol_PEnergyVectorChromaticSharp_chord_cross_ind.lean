-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.chord_cross_ind
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:29:11.088749+00:00
-- url     : https://prove2.me/submissions/80df3ee3-7ac8-455f-afad-0d448a16c8df

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_83.hex_a6.Thm_PEnergyVectorChromaticSharp_chord_cross_step

open PEnergyVectorChromaticSharp

theorem solution (a : Nat) (A s B : Int) (hA : 0 ≤ A) (hAs : A ≤ s) (hsB : s ≤ B) :
    ∀ c : Nat, (B ^ a - s ^ a) * (s ^ (a + c) - A ^ (a + c)) ≤ (B ^ (a + c) - s ^ (a + c)) * (s ^ a - A ^ a)
  | 0 => by simp only [Nat.add_zero]; rw [Int.mul_comm]; exact Int.le_refl _
  | c + 1 => by
      have ih := solution a A s B hA hAs hsB c
      have hs : 0 ≤ s := Int.le_trans hA hAs
      have h1 := Int.mul_le_mul_of_nonneg_left ih hs
      have h2 := chord_cross_step a (a + c) (by omega) A s B hA hAs hsB
      have hadd := Int.add_le_add h1 h2
      have hBs_split : B ^ (a + (c + 1)) - s ^ (a + (c + 1)) =
          s * (B ^ (a + c) - s ^ (a + c)) + B ^ (a + c) * (B - s) := by
        rw [← Nat.add_assoc, Int.pow_succ B (a + c), Int.pow_succ s (a + c)]
        simp only [Int.mul_sub]
        have t1 : s * B ^ (a + c) = B ^ (a + c) * s := Int.mul_comm _ _
        have t2 : s * s ^ (a + c) = s ^ (a + c) * s := Int.mul_comm _ _
        rw [t1, t2]; omega
      have hsA_split : s ^ (a + (c + 1)) - A ^ (a + (c + 1)) =
          s * (s ^ (a + c) - A ^ (a + c)) + A ^ (a + c) * (s - A) := by
        rw [← Nat.add_assoc, Int.pow_succ s (a + c), Int.pow_succ A (a + c)]
        simp only [Int.mul_sub]
        have t1 : s * s ^ (a + c) = s ^ (a + c) * s := Int.mul_comm _ _
        have t2 : s * A ^ (a + c) = A ^ (a + c) * s := Int.mul_comm _ _
        rw [t1, t2]; omega
      have eL : (B ^ a - s ^ a) * (s ^ (a + (c + 1)) - A ^ (a + (c + 1))) =
          s * ((B ^ a - s ^ a) * (s ^ (a + c) - A ^ (a + c))) + A ^ (a + c) * (s - A) * (B ^ a - s ^ a) := by
        rw [hsA_split, Int.mul_add]
        have t1 : (B ^ a - s ^ a) * (s * (s ^ (a + c) - A ^ (a + c))) =
            s * ((B ^ a - s ^ a) * (s ^ (a + c) - A ^ (a + c))) := by ac_rfl
        have t2 : (B ^ a - s ^ a) * (A ^ (a + c) * (s - A)) = A ^ (a + c) * (s - A) * (B ^ a - s ^ a) := by ac_rfl
        rw [t1, t2]
      have eR : (B ^ (a + (c + 1)) - s ^ (a + (c + 1))) * (s ^ a - A ^ a) =
          s * ((B ^ (a + c) - s ^ (a + c)) * (s ^ a - A ^ a)) + B ^ (a + c) * (B - s) * (s ^ a - A ^ a) := by
        rw [hBs_split, Int.add_mul]
        have t1 : s * (B ^ (a + c) - s ^ (a + c)) * (s ^ a - A ^ a) =
            s * ((B ^ (a + c) - s ^ (a + c)) * (s ^ a - A ^ a)) := by ac_rfl
        rw [t1]
      rw [eL, eR]; exact hadd
