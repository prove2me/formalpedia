-- Prove2me | solution 1 for MobiusLadderKPowerCore.pell_equation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:24:55.161756+00:00
-- url     : https://prove2.me/submissions/c3f78723-795f-4b0d-89c6-6ce66eaf8b2b

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
import Theorems.hex_ee.hex_d2.Thm_MobiusLadderKPowerCore_pell_step
import Theorems.hex_1b.hex_07.Thm_MobiusLadderKPowerCore_poly_pell_step

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) :
    pellLucas m * pellLucas m - 2 * pell m * pell m = altSign m := by
  induction m with
  | zero => decide
  | succ k ih =>
    have ⟨hLk, hPk⟩ := pell_step k
    rw [hLk, hPk, poly_pell_step, ih]
    rfl
