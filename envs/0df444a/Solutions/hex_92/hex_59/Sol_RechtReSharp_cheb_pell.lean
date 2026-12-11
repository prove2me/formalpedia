-- Prove2me | solution 1 for RechtReSharp.cheb_pell
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:40:00.798057+00:00
-- url     : https://prove2.me/submissions/cf6041e5-e628-42d8-8a46-34807f374a23

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_a0.hex_19.Thm_RechtReSharp_cheb_TU_coupled

open RechtReSharp

theorem solution (r : Nat) (x : Int) :
    chebT (r + 1) x * chebT (r + 1) x - (x * x - 1) * chebU r x * chebU r x = 1 := by
  induction r with
  | zero => simp [chebT, chebU]; grind
  | succ k ih =>
    have hstep := cheb_TU_coupled (k + 1) x
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep
    have ⟨hT, hU⟩ := hstep
    grind
