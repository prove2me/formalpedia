-- Prove2me | solution 2 for WoodallGCD.subchain_r_eq_tau_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:57:26.782515+00:00
-- url     : https://prove2.me/submissions/d3101b56-d12e-4315-8f62-888a884d8bda

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ : Nat) (hτ : τ ≥ 3) (m' : Int)
    (havg : (τ : Int) * m' ≤ (((τ * (τ - 1) * (τ - 2)) / 2 : Nat) : Int) + ((τ - 2 : Nat) : Int)) :
    2 * m' ≤ ((τ - 1 : Nat) : Int) * ((τ - 2 : Nat) : Int) := by
  obtain ⟨k, rfl⟩ : ∃ k, τ = k + 3 := ⟨τ - 3, by omega⟩
  have e1 : (k + 3 - 1 : Nat) = k + 2 := by omega
  have e2 : (k + 3 - 2 : Nat) = k + 1 := by omega
  rw [e1, e2] at havg ⊢
  -- (k+2)(k+1) = 2 * T
  obtain ⟨T, hT⟩ : ∃ T, (k+2)*(k+1) = 2*T := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · obtain ⟨j, hj⟩ : ∃ j, k = 2*j := ⟨k/2, by omega⟩
      subst hj
      exact ⟨(j+1)*(2*j+1), by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]; omega⟩
    · obtain ⟨j, hj⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
      subst hj
      exact ⟨(2*j+3)*(j+1), by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]; omega⟩
  have hS : (((k+3) * (k+2) * (k+1)) / 2 : Nat) = (k+3) * T := by
    rw [Nat.mul_assoc, hT, ← Nat.mul_assoc, Nat.mul_comm (k+3) 2, Nat.mul_assoc]
    omega
  rw [hS] at havg
  have hT' : ((k+2:Nat):Int)*((k+1:Nat):Int) = 2*(T:Int) := by exact_mod_cast hT
  have hc : (((k+3) * T : Nat) : Int) = ((k:Int)+3) * (T:Int) := by push_cast; rfl
  have hk3 : (((k+3 : Nat)) : Int) = (k:Int)+3 := by push_cast; rfl
  have hk1 : (((k+1 : Nat)) : Int) = (k:Int)+1 := by push_cast; rfl
  rw [hc, hk3, hk1] at havg
  rw [hT']
  by_cases h : m' ≤ T
  · omega
  · have h1 : m' ≥ (T:Int) + 1 := by omega
    have h3 : ((k:Int)+3) * m' ≥ ((k:Int)+3) * ((T:Int)+1) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h2 : ((k:Int)+3) * ((T:Int)+1) = ((k:Int)+3)*(T:Int) + ((k:Int)+3) := by rw [Int.mul_add, Int.mul_one]
    omega
