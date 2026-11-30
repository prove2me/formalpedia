-- Prove2me | solution 2 for MarkovScattering.ClockedTrace.determinant
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T04:31:41.980159+00:00
-- url     : https://prove2.me/submissions/861ce98f-15dc-4c40-a7a8-e97cf3055b1a

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-- Hidden states index the first block. The factor in the visible determinant is
one minus the direct transition and the resolvent for one hidden excursion. -/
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
  rw [blocks, Matrix.det_fromBlocks₁₁]
  simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sub_add_eq_sub_sub]
