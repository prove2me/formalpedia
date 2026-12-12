-- Prove2me | solution 1 for WoodallGCD.subchain_r_eq_tau_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:54:45.209485+00:00
-- url     : https://prove2.me/submissions/46944786-9a69-482f-bdbc-53915b5c4665

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ : Nat) (hτ : τ ≥ 3) (m' : Int)
    (havg : (τ : Int) * m' ≤ (((τ * (τ - 1) * (τ - 2)) / 2 : Nat) : Int) + ((τ - 2 : Nat) : Int)) :
    2 * m' ≤ ((τ - 1 : Nat) : Int) * ((τ - 2 : Nat) : Int) := by
  have hev : 2 ∣ (τ - 1) * (τ - 2) := by
    have : (τ - 1) % 2 = 0 ∨ (τ - 2) % 2 = 0 := by omega
    rcases this with h1 | h2
    · exact ⟨((τ - 1) / 2) * (τ - 2), by
        have hmul : 2 * ((τ - 1) / 2) = τ - 1 := by omega
        calc (τ - 1) * (τ - 2) = (2 * ((τ - 1) / 2)) * (τ - 2) := by rw [hmul]
          _ = 2 * (((τ - 1) / 2) * (τ - 2)) := Nat.mul_assoc _ _ _⟩
    · exact ⟨(τ - 1) * ((τ - 2) / 2), by
        have hmul : 2 * ((τ - 2) / 2) = τ - 2 := by omega
        calc (τ - 1) * (τ - 2) = (τ - 1) * (2 * ((τ - 2) / 2)) := by rw [hmul]
          _ = 2 * ((τ - 1) * ((τ - 2) / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm (τ - 1) 2, Nat.mul_assoc]⟩
  rcases hev with ⟨K, hK⟩
  have hdiv : (τ * (τ - 1) * (τ - 2)) / 2 = τ * K := by
    have hmul : τ * (τ - 1) * (τ - 2) = 2 * (τ * K) := by
      calc τ * (τ - 1) * (τ - 2) = τ * ((τ - 1) * (τ - 2)) := Nat.mul_assoc _ _ _
        _ = τ * (2 * K) := by rw [hK]
        _ = 2 * (τ * K) := by rw [← Nat.mul_assoc, Nat.mul_comm τ 2, Nat.mul_assoc]
    rw [hmul, Nat.mul_div_right _ (by omega)]
  rw [hdiv, Int.natCast_mul] at havg
  have hmle : m' ≤ (K : Int) := by
    by_cases hle : m' ≤ (K : Int)
    · exact hle
    · have hge : (K : Int) + 1 ≤ m' := by omega
      have hmul : (τ : Int) * ((K : Int) + 1) ≤ (τ : Int) * m' :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      rw [Int.mul_add, Int.mul_one] at hmul
      omega
  have hKint : ((τ - 1 : Nat) : Int) * ((τ - 2 : Nat) : Int) = 2 * (K : Int) := by
    have : (((τ - 1) * (τ - 2) : Nat) : Int) = ((2 * K : Nat) : Int) := by rw [hK]
    rw [Int.natCast_mul, Int.natCast_mul] at this
    exact this
  omega
