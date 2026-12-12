-- Prove2me | solution 1 for WoodallGCD.offchain_sink_projection_weight_ge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:53:02.106121+00:00
-- url     : https://prove2.me/submissions/fca23223-70e8-414c-804d-1421851b7a77

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (n : Nat) (y : Nat → Nat) :
    sumFin n (fun c => (y c : Int)) ≥ (leadOnes n y : Int) := by
  induction n with
  | zero => simp [sumFin, leadOnes]
  | succ k ih =>
    simp only [sumFin, leadOnes]
    have h0 : (0:Int) ≤ (y k : Int) := Int.natCast_nonneg _
    by_cases h : leadOnes k y = k ∧ y k = 1
    · obtain ⟨hp, hy⟩ := h
      rw [if_pos ⟨hp, hy⟩]
      rw [hp] at ih
      rw [hy]; omega
    · rw [if_neg h]; omega
