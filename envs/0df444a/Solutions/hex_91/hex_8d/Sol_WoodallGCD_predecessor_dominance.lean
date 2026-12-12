-- Prove2me | solution 1 for WoodallGCD.predecessor_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:48:07.514305+00:00
-- url     : https://prove2.me/submissions/399c1a77-5971-4f4f-b28d-79c31fe98e2f

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ : Nat) (hτ : τ ≥ 3) (ts tprev : Int)
    (hrec : ((τ - 1 : Nat) : Int) * ts + tprev ≥ -((τ - 2 : Nat) : Int))
    (hneg : ts ≤ -1) :
    tprev ≥ -ts ∧ tprev ≥ 1 := by
  have hk : -ts - 1 ≥ 0 := by omega
  have hmul_nn : ((τ - 2 : Nat) : Int) * (-ts - 1) ≥ 0 := Int.mul_nonneg (by omega) hk
  have h1 : ((τ - 1 : Nat) : Int) * ts = ((τ - 2 : Nat) : Int) * ts + ts := by
    have : ((τ - 1 : Nat) : Int) = ((τ - 2 : Nat) : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
  have h2 : ((τ - 2 : Nat) : Int) * (-ts - 1) = -(((τ - 2 : Nat) : Int) * ts) - ((τ - 2 : Nat) : Int) := by
    rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
  exact ⟨by omega, by omega⟩
