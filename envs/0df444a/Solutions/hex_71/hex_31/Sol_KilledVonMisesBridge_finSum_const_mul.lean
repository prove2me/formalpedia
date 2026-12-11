-- Prove2me | solution 1 for KilledVonMisesBridge.finSum_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:06:38.211276+00:00
-- url     : https://prove2.me/submissions/0a41ee3e-dbc7-4d19-b8af-b484d3616f16

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (N : Nat) (c : Rat) (f : Nat → Rat) :
    finSum N (fun i => c * f i) = c * finSum N f := by
  induction N with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    grind
