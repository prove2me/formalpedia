-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.clifford_general_s_capacity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:37:13.0829+00:00
-- url     : https://prove2.me/submissions/74a4877d-879a-4500-830f-4b0afafbc7d1

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (s n np nn kd : Nat)
    (hs : s ≥ 2)
    (htot : np + nn + kd = s * n)
    (hker : kd + 2 * s * nn ≥ s * n) :
    (np : Int) - (nn : Int) ≤ 2 * ((((s - 1) * n) / 2 : Nat) : Int) := by
  have h1 : (np : Int) - (nn : Int) ≤ (s : Int) * (n : Int) - 2 * (nn : Int) := by omega
  have h2 : (np : Int) - (nn : Int) ≤ 2 * ((s : Int) - 1) * (nn : Int) := by
    have hmul : (kd : Int) + 2 * (s : Int) * (nn : Int) ≥ (s : Int) * (n : Int) := by exact_mod_cast hker
    have hsum : (np : Int) + (nn : Int) + (kd : Int) = (s : Int) * (n : Int) := by exact_mod_cast htot
    grind
  by_cases hcase : 2 * nn ≤ n
  · have hbound : 2 * ((s : Int) - 1) * (nn : Int) ≤ ((s : Int) - 1) * (n : Int) := by
      have hs1 : (0 : Int) ≤ (s : Int) - 1 := by omega
      have h2n : (2 * nn : Int) ≤ (n : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_left h2n hs1
      grind
    have hdiv : 2 * ((((s - 1) * n) / 2 : Nat) : Int) + 1 ≥ ((s : Int) - 1) * (n : Int) := by
      have hcast : (((s - 1) * n : Nat) : Int) = ((s : Int) - 1) * (n : Int) := by
        have hsub : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
        rw [Int.natCast_mul, hsub]
      omega
    have heven : ∃ m : Int, 2 * ((s : Int) - 1) * (nn : Int) = 2 * m := ⟨((s : Int) - 1) * (nn : Int), by grind⟩
    omega
  · have hgt : 2 * nn ≥ n + 1 := by omega
    have hsn : (s : Int) * (n : Int) - 2 * (nn : Int) ≤ ((s : Int) - 1) * (n : Int) - 1 := by
      have hcast : (2 * nn : Int) ≥ (n : Int) + 1 := by omega
      grind
    have hdiv : 2 * ((((s - 1) * n) / 2 : Nat) : Int) ≥ ((s : Int) - 1) * (n : Int) - 1 := by
      have hcast : (((s - 1) * n : Nat) : Int) = ((s : Int) - 1) * (n : Int) := by
        have hsub : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
        rw [Int.natCast_mul, hsub]
      omega
    omega
