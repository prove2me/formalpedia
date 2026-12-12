-- Prove2me | solution 1 for AbelianRamsey.christoffelS_isBinary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:24:07.232369+00:00
-- url     : https://prove2.me/submissions/98a393f0-732d-44d2-8dba-32840077eb4d

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (r p c : Nat) (hr : 1 ≤ r) (hp : p ≤ r) :
    IsBinaryPrefix (christoffelS r p c) := by
  constructor
  · simp [christoffelS]
  · intro t
    unfold christoffelS
    have h1 : c / r ≤ (t * p + c) / r := Nat.div_le_div_right (Nat.le_add_left _ _)
    have h2 : (t * p + c) / r ≤ ((t + 1) * p + c) / r :=
      Nat.div_le_div_right (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have h3 : ((t + 1) * p + c) / r ≤ (t * p + c) / r + 1 := by
      have hle : (t + 1) * p + c ≤ (t * p + c) + r := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hdiv := Nat.div_le_div_right (c := r) hle
      rw [Nat.add_div_right _ (by omega)] at hdiv
      exact hdiv
    omega
