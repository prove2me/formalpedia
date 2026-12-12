-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.kantorovich_linear_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:26:24.48357+00:00
-- url     : https://prove2.me/submissions/2af43406-6380-4af7-bcd7-eb35a9a95440

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_53.hex_a3.Thm_PEnergyVectorChromaticSharp_int_pow_nonneg
import Theorems.hex_0d.hex_b5.Thm_PEnergyVectorChromaticSharp_kantorovich_step_alg

open PEnergyVectorChromaticSharp

theorem solution (smin smax : Int) (hsmin : 0 ≤ smin) (m : Nat) :
    ∀ ss : List Int,
      (∀ s ∈ ss, smin ≤ s ∧ s ≤ smax) ->
      smin * smax * sumPow (2 * m) ss + sumPow (2 * m + 2) ss ≤
        (smin + smax) * sumPow (2 * m + 1) ss
  | [], _ => by simp only [sumPow, Int.mul_zero, Int.add_zero]; exact Int.le_refl 0
  | s :: ss, hmem => by
      have hs_b := hmem s (List.Mem.head ss)
      have htail := solution smin smax hsmin m ss (fun x hx => hmem x (List.Mem.tail s hx))
      have hs0 : 0 ≤ s := Int.le_trans hsmin hs_b.1
      have hterm : 0 ≤ (smax - s) * (s - smin) * s ^ (2 * m) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.sub_nonneg.mpr hs_b.2) (Int.sub_nonneg.mpr hs_b.1))
          (int_pow_nonneg s hs0 (2 * m))
      have hdiff : (smin + smax) * s ^ (2 * m + 1) - (smin * smax * s ^ (2 * m) + s ^ (2 * m + 2)) =
          (smax - s) * (s - smin) * s ^ (2 * m) := by
        rw [Int.pow_succ s (2 * m), Int.pow_succ s (2 * m + 1), Int.pow_succ s (2 * m)]
        exact kantorovich_step_alg smin smax s (s ^ (2 * m))
      have hhead : smin * smax * s ^ (2 * m) + s ^ (2 * m + 2) ≤ (smin + smax) * s ^ (2 * m + 1) :=
        Int.sub_nonneg.mp (by rw [hdiff]; exact hterm)
      have hcomb := Int.add_le_add hhead htail
      simp only [sumPow, Int.mul_add]
      have hrearr :
          smin * smax * s ^ (2 * m) + smin * smax * sumPow (2 * m) ss +
            (s ^ (2 * m + 2) + sumPow (2 * m + 2) ss) =
          (smin * smax * s ^ (2 * m) + s ^ (2 * m + 2)) +
            (smin * smax * sumPow (2 * m) ss + sumPow (2 * m + 2) ss) := by ac_rfl
      rw [hrearr]; exact hcomb
