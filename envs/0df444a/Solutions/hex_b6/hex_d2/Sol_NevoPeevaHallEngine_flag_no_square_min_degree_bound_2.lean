-- Prove2me | solution 2 for NevoPeevaHallEngine.flag_no_square_min_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:00:13.892526+00:00
-- url     : https://prove2.me/submissions/d1dba82f-4bfc-4e5e-95f4-609425987da1

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution (d ℓ U : Nat)
    (hℓ5 : 5 ≤ ℓ) (hℓd : ℓ ≤ d)
    (hdc : 2 * U + (ℓ - 2) * (d - ℓ) + 3 * ℓ ≥ ℓ * d) :
    d ≤ U ∧ 2 * d + 1 ≤ 1 + d + U ∧ (6 ≤ d → 13 ≤ 1 + d + U) := by
  have h2U : 2 * d ≤ 2 * U := by
    have hZ : (ℓ : Int) * (d : Int) ≤
        2 * (U : Int) + ((ℓ : Int) - 2) * ((d : Int) - (ℓ : Int)) + 3 * (ℓ : Int) := by
      have h1 : ((ℓ - 2 : Nat) : Int) = (ℓ : Int) - 2 := by omega
      have h2 : ((d - ℓ : Nat) : Int) = (d : Int) - (ℓ : Int) := by omega
      have hcast : ((ℓ * d : Nat) : Int) ≤ ((2 * U + (ℓ - 2) * (d - ℓ) + 3 * ℓ : Nat) : Int) :=
        Int.ofNat_le.mpr hdc
      rw [Int.natCast_mul, Int.natCast_add, Int.natCast_add,
          Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, h1, h2] at hcast
      exact hcast
    have hexp : ((ℓ : Int) - 2) * ((d : Int) - (ℓ : Int)) =
        (ℓ : Int) * (d : Int) - (ℓ : Int) * (ℓ : Int) - 2 * (d : Int) + 2 * (ℓ : Int) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have hnonneg : 0 ≤ (ℓ : Int) * ((ℓ : Int) - 5) := Int.mul_nonneg (by omega) (by omega)
    have hlin : (ℓ : Int) * ((ℓ : Int) - 5) = (ℓ : Int) * (ℓ : Int) - 5 * (ℓ : Int) := by
      rw [Int.mul_sub]; omega
    omega
  refine ⟨by omega, by omega, fun hd6 => by omega⟩
