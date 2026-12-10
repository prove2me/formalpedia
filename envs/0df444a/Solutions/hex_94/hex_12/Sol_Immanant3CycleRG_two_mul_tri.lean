-- Prove2me | solution 1 for Immanant3CycleRG.two_mul_tri
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:56:21.48035+00:00
-- url     : https://prove2.me/submissions/8f3c7e12-6d15-49f4-9fd6-31943d87caa3

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (r : Nat) : 2 * tri r = r * (r + 1) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have hstep : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      have h1 : (k + 1) * (k + 2) = k * (k + 2) + (k + 2) := Nat.succ_mul k (k + 2)
      have h2 : k * (k + 2) = k * (k + 1) + k := Nat.mul_succ k (k + 1)
      omega
    unfold tri at ih ⊢
    rw [hstep]
    omega
