-- Prove2me | solution 1 for MobiusLadderKPowerCore.uSeq_mat_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:24:21.347107+00:00
-- url     : https://prove2.me/submissions/156113e1-cf87-4600-93c5-2a8b4e173d7c

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) :
    Mat2.pow M6 (m + 1) = ⟨-(uSeq m), uSeq (m + 1), -(uSeq (m + 1)), uSeq (m + 2)⟩ := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change Mat2.mul M6 (Mat2.pow M6 (k + 1)) = _
    rw [ih]
    simp only [Mat2.mul, M6, uSeq]
    congr 1 <;> omega
