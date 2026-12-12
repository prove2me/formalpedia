-- Prove2me | solution 1 for WoodallGCD.sumFin_shift_helper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:49:09.44591+00:00
-- url     : https://prove2.me/submissions/5e6e6b6c-6e08-402a-a459-fd64fab64a84

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ : Nat) (hτ : τ ≥ 1) (t : Nat → Int) (k : Nat) (hk : k < τ) :
    sumFin (k + 1) (fun i => t ((i + τ - 1) % τ)) = t (τ - 1) + sumFin k t := by
  induction k with
  | zero =>
    have h0 : (0 + τ - 1) % τ = τ - 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [sumFin, h0]
    omega
  | succ m ih =>
    have hm : m < τ := by omega
    have hstep : (m + 1 + τ - 1) % τ = m := by
      have : m + 1 + τ - 1 = m + τ := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    calc
      sumFin (m + 1 + 1) (fun i => t ((i + τ - 1) % τ))
        = sumFin (m + 1) (fun i => t ((i + τ - 1) % τ)) + t ((m + 1 + τ - 1) % τ) := rfl
      _ = (t (τ - 1) + sumFin m t) + t m := by rw [ih hm, hstep]
      _ = t (τ - 1) + (sumFin m t + t m) := by omega
      _ = t (τ - 1) + sumFin (m + 1) t := rfl
