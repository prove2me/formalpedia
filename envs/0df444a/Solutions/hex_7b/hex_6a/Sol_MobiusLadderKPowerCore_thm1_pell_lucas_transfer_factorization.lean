-- Prove2me | solution 1 for MobiusLadderKPowerCore.thm1_pell_lucas_transfer_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:27:55.403774+00:00
-- url     : https://prove2.me/submissions/9f5f3ec5-3dbc-41e1-86fa-af1178dc0876

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
import Theorems.hex_db.hex_42.Thm_MobiusLadderKPowerCore_det_Q_eq_four
import Theorems.hex_aa.hex_50.Thm_MobiusLadderKPowerCore_one_add_uSeq_succ2
import Theorems.hex_5d.hex_8d.Thm_MobiusLadderKPowerCore_one_sub_uSeq
import Theorems.hex_85.hex_d2.Thm_MobiusLadderKPowerCore_pellLucas_odd
import Theorems.hex_a6.hex_62.Thm_MobiusLadderKPowerCore_uSeq_mat_pow
import Theorems.hex_f1.hex_23.Thm_MobiusLadderKPowerCore_uSeq_pell_lucas

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) :
    let Q := Mat2.add (Mat2.smul (pell (m + 1)) M6)
                      (Mat2.smul (pellShift (m + 1)) Mat2.id)
    Mat2.add (Mat2.pow M6 (m + 1)) Mat2.id
      = Mat2.smul (altSign m * pellLucas (m + 1)) Q ∧
    Mat2.det Q = altSign (m + 1) * 4 ∧
    pellLucas (m + 1) % 2 = 1 := by
  dsimp only
  refine ⟨?_, det_Q_eq_four m, pellLucas_odd (m + 1)⟩
  rw [uSeq_mat_pow m]
  simp only [Mat2.add, Mat2.id, Mat2.smul, M6]
  have hA := one_sub_uSeq m
  have hB := (uSeq_pell_lucas m).2
  have hD := one_add_uSeq_succ2 m
  congr 1
  · have t1 : pell (m + 1) * 0 + pellShift (m + 1) * 1 = pellShift (m + 1) := by omega
    rw [t1]; omega
  · have t2 : pell (m + 1) * 1 + pellShift (m + 1) * 0 = pell (m + 1) := by omega
    rw [t2]; omega
  · have t3 : pell (m + 1) * (-1) + pellShift (m + 1) * 0 = -(pell (m + 1)) := by omega
    rw [t3, Int.mul_neg]; omega
  · have t4 : pell (m + 1) * (-6) + pellShift (m + 1) * 1 = pellShift (m + 1) - 6 * pell (m + 1) := by
      omega
    rw [t4]; omega
