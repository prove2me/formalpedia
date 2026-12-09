-- Prove2me | solution 1 for MobiusLadderKPowerCore.altSign_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:23:36.048965+00:00
-- url     : https://prove2.me/submissions/2017f80f-6802-46d1-b7ae-734f3fdd7551

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) : altSign m * altSign m = 1 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change (-(altSign k)) * (-(altSign k)) = 1
    rw [Int.neg_mul_neg]
    exact ih
