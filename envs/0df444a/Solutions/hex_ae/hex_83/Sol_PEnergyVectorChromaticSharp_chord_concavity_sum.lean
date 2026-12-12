-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.chord_concavity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:29:44.559406+00:00
-- url     : https://prove2.me/submissions/eba62051-e56d-4412-a576-a4fe94231b80

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_d3.hex_df.Thm_PEnergyVectorChromaticSharp_chord_concavity_pointwise
import Theorems.hex_11.hex_fd.Thm_PEnergyVectorChromaticSharp_int_pow_add
import Theorems.hex_53.hex_a3.Thm_PEnergyVectorChromaticSharp_int_pow_nonneg

open PEnergyVectorChromaticSharp

theorem solution (a c m : Nat) (A B : Int) (hA : 0 ≤ A) :
    ∀ ss : List Int, (∀ s ∈ ss, A ≤ s ∧ s ≤ B) ->
      (B ^ a - A ^ a) * sumPow ((m + 1) * (a + c)) ss
        + (B ^ (a + c) * A ^ a - A ^ (a + c) * B ^ a) * sumPow (m * (a + c)) ss
      ≤ (B ^ (a + c) - A ^ (a + c)) * sumPow (m * (a + c) + a) ss
  | [], _ => by simp only [sumPow, Int.mul_zero, Int.add_zero]; exact Int.le_refl 0
  | s :: ss, hmem => by
      have hs := hmem s (List.Mem.head ss)
      have htail := solution a c m A B hA ss (fun x hx => hmem x (List.Mem.tail s hx))
      have hs0 : 0 ≤ s := Int.le_trans hA hs.1
      have hpt := chord_concavity_pointwise a c A s B hA hs.1 hs.2
      have hwt : 0 ≤ s ^ (m * (a + c)) := int_pow_nonneg s hs0 (m * (a + c))
      have hhead := Int.mul_le_mul_of_nonneg_right hpt hwt
      have he1 : s ^ (a + c) * s ^ (m * (a + c)) = s ^ ((m + 1) * (a + c)) := by
        rw [← int_pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have he2 : s ^ a * s ^ (m * (a + c)) = s ^ (m * (a + c) + a) := by
        rw [← int_pow_add, Nat.add_comm]
      rw [Int.add_mul, Int.mul_assoc, he1, Int.mul_assoc, he2] at hhead
      have hcomb := Int.add_le_add hhead htail
      simp only [sumPow, Int.mul_add]
      have hrearr :
          (B ^ a - A ^ a) * s ^ ((m + 1) * (a + c)) + (B ^ a - A ^ a) * sumPow ((m + 1) * (a + c)) ss
          + ((B ^ (a + c) * A ^ a - A ^ (a + c) * B ^ a) * s ^ (m * (a + c))
             + (B ^ (a + c) * A ^ a - A ^ (a + c) * B ^ a) * sumPow (m * (a + c)) ss)
          = ((B ^ a - A ^ a) * s ^ ((m + 1) * (a + c))
             + (B ^ (a + c) * A ^ a - A ^ (a + c) * B ^ a) * s ^ (m * (a + c)))
            + ((B ^ a - A ^ a) * sumPow ((m + 1) * (a + c)) ss
               + (B ^ (a + c) * A ^ a - A ^ (a + c) * B ^ a) * sumPow (m * (a + c)) ss) := by ac_rfl
      rw [hrearr]; exact hcomb
