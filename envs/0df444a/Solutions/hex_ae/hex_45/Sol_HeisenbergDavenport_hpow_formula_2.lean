-- Prove2me | solution 2 for HeisenbergDavenport.hpow_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:05:21.345311+00:00
-- url     : https://prove2.me/submissions/fbc47c13-5949-40b8-8e9d-d29cdc35bf11

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) (g : HElem) (n : Nat) :
    hpow k g n = ⟨(n : Int) * g.x, (n : Int) * g.y, (n : Int) * g.a⟩ := by
  induction n with
  | zero =>
    unfold hpow hone
    simp
  | succ n ih =>
    unfold hpow
    rw [ih]
    unfold hmul det2
    have hdet : g.x * ((n : Int) * g.y) - g.y * ((n : Int) * g.x) = 0 := by
      have h1 : g.x * ((n : Int) * g.y) = (n : Int) * (g.x * g.y) := by
        rw [← Int.mul_assoc, Int.mul_comm g.x (n : Int), Int.mul_assoc]
      have h2 : g.y * ((n : Int) * g.x) = (n : Int) * (g.x * g.y) := by
        rw [← Int.mul_assoc, Int.mul_comm g.y (n : Int), Int.mul_assoc, Int.mul_comm g.y g.x]
      rw [h1, h2]
      omega
    rw [hdet]
    have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    simp only [hn, Int.add_mul, Int.one_mul, HElem.mk.injEq]
    refine ⟨by omega, by omega, by omega⟩
