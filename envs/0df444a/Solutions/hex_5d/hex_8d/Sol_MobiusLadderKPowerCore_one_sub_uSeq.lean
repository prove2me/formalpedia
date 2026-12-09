-- Prove2me | solution 1 for MobiusLadderKPowerCore.one_sub_uSeq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:26:30.965249+00:00
-- url     : https://prove2.me/submissions/21c5e92a-3b93-4f74-a9b9-deb4e9aafaca

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
import Theorems.hex_a7.hex_8c.Thm_MobiusLadderKPowerCore_altSign_sq
import Theorems.hex_18.hex_12.Thm_MobiusLadderKPowerCore_one_sub_combine
import Theorems.hex_bd.hex_6d.Thm_MobiusLadderKPowerCore_pell_equation
import Theorems.hex_ee.hex_d2.Thm_MobiusLadderKPowerCore_pell_step
import Theorems.hex_f1.hex_23.Thm_MobiusLadderKPowerCore_uSeq_pell_lucas

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) :
    1 - uSeq m = altSign m * pellLucas (m + 1) * pellShift (m + 1) := by
  cases m with
  | zero => decide
  | succ k =>
    change 1 - uSeq (k + 1) = altSign (k + 1) * pellLucas (k + 2) * pell k
    have hU := (uSeq_pell_lucas k).2
    rw [hU]
    have hL2 : pellLucas (k + 2) = 2 * pellLucas (k + 1) + pellLucas k := rfl
    have ⟨hLk, hPk⟩ := pell_step k
    have hS1 : altSign (k + 1) = -(altSign k) := rfl
    rw [hL2, hLk, hPk, hS1]
    have hL3 : 2 * (pellLucas k + 2 * pell k) + pellLucas k = 3 * pellLucas k + 4 * pell k := by omega
    rw [hL3]
    exact one_sub_combine (altSign k) (pellLucas k) (pell k) (pell_equation k) (altSign_sq k)
