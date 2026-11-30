-- Prove2me | solution 1 for N4Code.Y5WeightCond_dRow3Less_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:32:34.223353+00:00
-- url     : https://prove2.me/submissions/bb4d836e-9049-41b8-9a0b-346b28cfcaa6

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_59.hex_76.Thm_N4Code_class1_W3prime_w6_window
import Theorems.hex_ad.hex_4c.Thm_N4Code_w5_eq_w5Arg_of_Y5WeightCond
import Theorems.hex_1b.hex_6f.Thm_N4Code_count5_sub_w5Arg_of_eq
import Theorems.hex_3b.hex_30.Thm_N4Code_w5Arg_eq
import Theorems.hex_9b.hex_f7.Thm_N4Code_Even_add_of_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d w3 w5 w6 : ℕ)
    (hd : 1 ≤ d) (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h1 : count C 1 = 1)
    (h35 : count C 3 ≤ count C 5) (hw3 : w3 ≤ count C 3) (hw5 : w5 ≤ count C 5)
    (hw6 : w6 ≤ count C 6) :
    (Y5WeightCond C w3 w5 w6 ∧ dRow3Less C w3 w5 w6 d) ↔
      (w5 = w5Arg C w6 ∧ W5mem C d w3 w6) := by
  constructor
  · intro h
    rcases h with ⟨hY, hless⟩
    have hw5eq : w5 = w5Arg C w6 := w5_eq_w5Arg_of_Y5WeightCond C w3 w5 w6 hpar35 hY
    refine ⟨hw5eq, ?_⟩
    rcases hY with ⟨heq, hsum3, hdiff3⟩
    have hpar36_sum : Even (count C 3 + count C 6) := Even_add_of_iff hpar36
    rcases hpar36_sum with ⟨k36, hk36⟩
    have hsum36 : count C 3 + count C 6 + 2 ≤ 2 * (w3 + w6) := by omega
    have hdiff36 : 2 * w6 + count C 3 + 2 ≤ 2 * w3 + count C 6 := by omega
    have hth : n + count C 3 + 1 ≤ 2 * w3 + 2 * d := by
      have htot : count C 1 + count C 3 + count C 5 + count C 6 = n := by
        simp [totalCounts] at htotal
        omega
      have hpar56 : Even (count C 5 + count C 6) := Even_add_of_iff hpar35
      rcases hpar56 with ⟨k56, hk56⟩
      have hc5 : count C 5 - w5Arg C w6 = (count C 5 + count C 6) / 2 - w6 := by
        apply count5_sub_w5Arg_of_eq C w6 hpar35
        simpa [hw5eq] using heq
      have hsum56_div : (count C 5 + count C 6) / 2 = k56 := by
        rw [hk56, ← two_mul k56, Nat.mul_div_right k56 (by decide : 0 < 2)]
      have hless' : count C 3 - w3 + k56 < d := by
        have hh : (count C 3 - w3) + (count C 5 - w5) + w6 < d := hless
        rw [hw5eq] at hh
        rw [hc5] at hh
        rw [hsum56_div] at hh
        omega
      have hrel : count C 3 + 2 * k56 = n - 1 := by omega
      have hpar_n : Even (n + count C 3 - 1) := by
        refine ⟨count C 3 + k56, ?_⟩
        omega
      rcases hpar_n with ⟨kn, hkn⟩
      omega
    unfold W5mem
    exact ⟨hsum36, hdiff36, hth, hw3, hw6⟩
  · intro h
    rcases h with ⟨hw5eq, hW5⟩
    rcases hW5 with ⟨hsum36, hdiff36, hth, hw3', hw6'⟩
    refine ⟨?_, ?_⟩
    · unfold Y5WeightCond
      have hwin := class1_W3prime_w6_window C w3 w6 hsum36 hdiff36 hw3
      have hw6lo : (count C 6 - count C 5) / 2 ≤ w6 := by
        by_cases h56 : count C 5 ≤ count C 6
        · have hsub_even : Even (count C 6 - count C 5) := (Nat.even_sub h56).2 hpar35.symm
          rcases hsub_even with ⟨k, hk⟩
          rw [hk, ← two_mul k, Nat.mul_div_right k (by decide : 0 < 2)]
          have hwin1 : count C 6 + 2 ≤ count C 3 + 2 * w6 := hwin.1
          omega
        · rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge h56))]
          simp
      have heq : count C 6 + 2 * w5 = count C 5 + 2 * w6 := by
        rw [hw5eq]
        exact w5Arg_eq C w6 hpar35 hw6lo
      have hsum3 : count C 3 + count C 5 + 1 ≤ 2 * (w3 + w5) := by omega
      have hdiff3 : count C 3 + 2 * w6 + 1 ≤ 2 * w3 + count C 6 := by omega
      exact ⟨heq, hsum3, hdiff3⟩
    · unfold dRow3Less
      have htot : count C 1 + count C 3 + count C 5 + count C 6 = n := by
        simp [totalCounts] at htotal
        omega
      have hpar56 : Even (count C 5 + count C 6) := Even_add_of_iff hpar35
      rcases hpar56 with ⟨k56, hk56⟩
      have hwin := class1_W3prime_w6_window C w3 w6 hsum36 hdiff36 hw3
      have hw6lo : (count C 6 - count C 5) / 2 ≤ w6 := by
        by_cases h56 : count C 5 ≤ count C 6
        · have hsub_even : Even (count C 6 - count C 5) := (Nat.even_sub h56).2 hpar35.symm
          rcases hsub_even with ⟨k, hk⟩
          rw [hk, ← two_mul k, Nat.mul_div_right k (by decide : 0 < 2)]
          have hwin1 : count C 6 + 2 ≤ count C 3 + 2 * w6 := hwin.1
          omega
        · rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge h56))]
          simp
      have heq' : count C 6 + 2 * w5Arg C w6 = count C 5 + 2 * w6 :=
        w5Arg_eq C w6 hpar35 hw6lo
      have hc5 : count C 5 - w5Arg C w6 = (count C 5 + count C 6) / 2 - w6 :=
        count5_sub_w5Arg_of_eq C w6 hpar35 heq'
      have hsum56_div : (count C 5 + count C 6) / 2 = k56 := by
        rw [hk56, ← two_mul k56, Nat.mul_div_right k56 (by decide : 0 < 2)]
      have hrel : count C 3 + 2 * k56 = n - 1 := by omega
      have hpar_n : Even (n + count C 3 - 1) := by
        refine ⟨count C 3 + k56, ?_⟩
        omega
      rcases hpar_n with ⟨kn, hkn⟩
      have hlt : count C 3 - w3 + k56 < d := by omega
      rw [hw5eq, hc5, hsum56_div]
      omega
end N4Code
