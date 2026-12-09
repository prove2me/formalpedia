-- Prove2me | solution 1 for MobiusLadderKPowerCore.pellLucas_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:24:09.657166+00:00
-- url     : https://prove2.me/submissions/e1d68046-74a4-4e96-bb1e-cc858b5ae736

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) : pellLucas m % 2 = 1 := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have ih := solution k
    simp only [pellLucas]
    omega
