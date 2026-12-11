-- Prove2me | solution 1 for RechtReSharp.cheb_TU_coupled
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:39:43.844974+00:00
-- url     : https://prove2.me/submissions/6e1a09b6-25fd-4ebd-92e9-f5b561ec795b

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (r : Nat) (x : Int) :
    chebT (r + 1) x = x * chebT r x + (x * x - 1) * (if r = 0 then 0 else chebU (r - 1) x) ∧
    chebU r x = chebT r x + x * (if r = 0 then 0 else chebU (r - 1) x) := by
  induction r with
  | zero => simp [chebT, chebU]
  | succ k ih =>
    cases k with
    | zero => simp [chebT, chebU]; grind
    | succ m =>
      have ⟨hT, hU⟩ := ih
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hT hU ⊢
      constructor
      · simp [chebT] at hT hU ⊢; grind
      · simp [chebU] at hT hU ⊢; grind
