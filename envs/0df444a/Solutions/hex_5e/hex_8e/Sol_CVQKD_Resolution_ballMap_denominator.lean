-- Prove2me | solution 1 for CVQKD.Resolution.ballMap_denominator
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:57.841726+00:00
-- url     : https://prove2.me/submissions/054396ec-ae88-4daa-b970-aff480c08c74

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_66.hex_ab.Thm_CVQKD_Resolution_leftRoot_intertwining
import Theorems.hex_4f.hex_ee.Thm_CVQKD_Resolution_mixed_isUnit

noncomputable section

section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem rightRoot_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    A.conjTranspose * leftRoot A = rightRoot A * A.conjTranspose := by
  have h := congrArg Matrix.conjTranspose (leftRoot_intertwining A hA)
  simpa only [conjTranspose_mul, (leftRoot_hermitian A).eq,
    (rightRoot_hermitian A).eq] using h
end CVQKD.Resolution
end

open Matrix
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    1 - A.conjTranspose * ballMap A Z =
      rightRoot A * (1 - A.conjTranspose * Z)⁻¹ * rightRoot A := by
  let := (mixed_isUnit A Z hA hZ).invertible
  have hQ := rightRoot_mul_self A hA
  have hI : 1 + A.conjTranspose * Z * (1 - A.conjTranspose * Z)⁻¹ =
      (1 - A.conjTranspose * Z)⁻¹ := by
    have h := Matrix.mul_inv_of_invertible (1 - A.conjTranspose * Z)
    simp only [sub_mul, one_mul] at h
    exact (eq_add_of_sub_eq h).symm
  unfold ballMap
  rw [mul_sub]
  simp only [← mul_assoc]
  rw [rightRoot_intertwining A hA]
  calc
    _ = (1 - A.conjTranspose * A) +
        rightRoot A * (A.conjTranspose * Z * (1 - A.conjTranspose * Z)⁻¹) * rightRoot A := by
      noncomm_ring
    _ = rightRoot A * (1 + A.conjTranspose * Z * (1 - A.conjTranspose * Z)⁻¹) * rightRoot A := by
      rw [mul_add, mul_one, add_mul, hQ]
      rfl
    _ = _ := by rw [hI]
