-- Prove2me | solution 1 for MarkovScattering.ClockedTrace.determinant
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:27:26.651831+00:00
-- url     : https://prove2.me/submissions/c6c427a8-c834-49fb-80b3-46e1087cbf55

import Theorems.hex_8f.hex_4f.Thm_FamousTheorems_schur_complement_determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

theorem solution
    {H V R : Type*} [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V] [CommRing R]
    (z : R) (hh : Matrix H H R) (hv : Matrix H V R) (vh : Matrix V H R) (vv : Matrix V V R)
    [Invertible (1 - z • hh)] :
    (1 - z • Matrix.fromBlocks hh hv vh vv).det =
      (1 - z • hh).det *
      (1 - (z • vv + (z * z) • (vh * ⅟(1 - z • hh) * hv))).det := by
  have blocks : (1 - z • Matrix.fromBlocks hh hv vh vv) =
      Matrix.fromBlocks (1 - z • hh) (-(z • hv)) (-(z • vh)) (1 - z • vv) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  rw [blocks, FamousTheorems.schur_complement_determinant]
  simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sub_add_eq_sub_sub]
