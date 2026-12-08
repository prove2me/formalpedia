-- Prove2me | solution 1 for QFairEx.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:02:38.761248+00:00
-- url     : https://prove2.me/submissions/d888c686-afdb-458f-a379-ea00d278bf33

import Mathlib
import Definitions.hex_7f.hex_bd.Def_QFairEx_SupportedOn
import Definitions.hex_23.hex_2f.Def_QFairEx_bb84
import Definitions.hex_f8.hex_7a.Def_QFairEx_clonedPOVM

namespace QFairEx

open Matrix

namespace Thm47Aux

theorem bb84_ff : bb84 false false = ![1, 0] := by
  ext i; fin_cases i <;> simp [bb84, ket0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem bb84_ft : bb84 false true = ![0, 1] := by
  ext i; fin_cases i <;> simp [bb84, ket0, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem bb84_tf : bb84 true false = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by
  ext i; fin_cases i <;> simp [bb84, ket0, hadamard, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem bb84_tt : bb84 true true = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by
  ext i; fin_cases i <;>
    simp [bb84, ket0, hadamard, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

end Thm47Aux

end QFairEx

open QFairEx Matrix QFairEx.Thm47Aux in
theorem solution (θ x : Bool) :
    (clonedPOVM θ * pureDensity (fun a : Fin 2 × Fin 2 => bb84 θ x a.1 * bb84 θ x a.2)).trace.re =
      3 / 4 := by
  have h : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  cases θ <;> cases x <;>
    simp [clonedPOVM, pureDensity, Matrix.trace, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      bb84_ff, bb84_ft, bb84_tf, bb84_tt] <;> simp only [h] <;> norm_num
