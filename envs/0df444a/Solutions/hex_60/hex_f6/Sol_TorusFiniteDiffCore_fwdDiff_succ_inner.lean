-- Prove2me | solution 1 for TorusFiniteDiffCore.fwdDiff_succ_inner
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:35:22.232361+00:00
-- url     : https://prove2.me/submissions/abd6a415-0719-48c1-bde9-90cfb6bba3a2

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem solution (k : Nat) (f : Int → Int) (x : Int) :
    fwdDiff (k + 1) f x = fwdDiff k (fun t => f (t + 1) - f t) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    unfold fwdDiff
    rw [ih (x + 1), ih x]
