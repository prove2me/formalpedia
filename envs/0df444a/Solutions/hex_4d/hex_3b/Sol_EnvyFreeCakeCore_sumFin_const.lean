-- Prove2me | solution 1 for EnvyFreeCakeCore.sumFin_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:08:37.076153+00:00
-- url     : https://prove2.me/submissions/3117ab7f-e1dc-47ac-86d5-d57cf0f96a41

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore

theorem solution (n : Nat) (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => unfold sumFin; simp
  | succ n ih =>
    unfold sumFin
    dsimp only
    rw [ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
