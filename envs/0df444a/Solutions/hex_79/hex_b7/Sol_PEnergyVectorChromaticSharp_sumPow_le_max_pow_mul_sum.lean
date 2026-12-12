-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.sumPow_le_max_pow_mul_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:25:17.894016+00:00
-- url     : https://prove2.me/submissions/374a3d1b-f53d-4c27-91f2-0a959a068769

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_dc.hex_2d.Thm_PEnergyVectorChromaticSharp_int_pow_le_pow

open PEnergyVectorChromaticSharp

theorem solution (k : Int) (hk : 0 ≤ k) (e : Nat) :
    ∀ ss : List Int, (∀ s ∈ ss, 0 ≤ s ∧ s ≤ k) ->
      sumPow (e + 1) ss ≤ k ^ e * sumPow 1 ss
  | [], _ => by simp only [sumPow, Int.mul_zero]; exact Int.le_refl 0
  | s :: ss, hmem => by
      have hs := hmem s (List.Mem.head ss)
      have htail := solution k hk e ss (fun x hx => hmem x (List.Mem.tail s hx))
      have hpow : s ^ e ≤ k ^ e := int_pow_le_pow hs.1 hs.2 e
      have hhead : s ^ (e + 1) ≤ k ^ e * s := by
        rw [Int.pow_succ]
        exact Int.mul_le_mul_of_nonneg_right hpow hs.1
      have hs1 : s ^ 1 = s := by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
      simp only [sumPow, hs1, Int.mul_add]
      exact Int.add_le_add hhead htail
