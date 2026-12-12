-- Prove2me | solution 2 for WoodallGCD.predecessor_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:48:16.523623+00:00
-- url     : https://prove2.me/submissions/a4829724-3078-46d2-90e4-9a74e8ced1d4

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ : Nat) (hτ : τ ≥ 3) (ts tprev : Int)
    (hrec : ((τ - 1 : Nat) : Int) * ts + tprev ≥ -((τ - 2 : Nat) : Int))
    (hneg : ts ≤ -1) :
    tprev ≥ -ts ∧ tprev ≥ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, τ = m + 3 := ⟨τ - 3, by omega⟩
  have e1 : ((m + 3 - 1 : Nat) : Int) = m + 2 := by omega
  have e2 : ((m + 3 - 2 : Nat) : Int) = m + 1 := by omega
  rw [e1, e2] at hrec
  have hm : (m:Int) ≥ 0 := by omega
  have k : ((m:Int) + 2) * ts ≤ -((m:Int)+2) := by
    have := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0:Int) ≤ (m:Int)+2)
    omega
  have k2 : ((m:Int) + 2) * ts = (m:Int) * ts + 2 * ts := by rw [Int.add_mul]
  have k3 : (m:Int) * ts ≤ -(m:Int) := by
    have := Int.mul_le_mul_of_nonneg_left hneg hm
    omega
  constructor <;> omega
