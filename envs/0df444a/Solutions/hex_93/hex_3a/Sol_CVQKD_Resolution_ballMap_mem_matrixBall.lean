-- Prove2me | solution 1 for CVQKD.Resolution.ballMap_mem_matrixBall
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:57.988906+00:00
-- url     : https://prove2.me/submissions/3e861519-1bdd-43f5-b53d-72ce58f232dc

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_ca.hex_ad.Thm_CVQKD_Resolution_ballMap_defect
import Theorems.hex_fd.hex_32.Thm_CVQKD_Resolution_one_sub_mul_conjTranspose_isUnit

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) : ballMap A Z ∈ matrixBall := by
  change (1 - ballMap A Z * (ballMap A Z).conjTranspose).PosDef
  rw [ballMap_defect A Z Z hA hZ hZ]
  have hL : IsUnit (leftRoot A * (1 - Z * A.conjTranspose)⁻¹) :=
    (leftRoot_isUnit A hA).mul ((Matrix.isUnit_nonsing_inv_iff).mpr
      (one_sub_mul_conjTranspose_isUnit Z A hZ hA))
  convert hL.posDef_star_right_conjugate_iff.mpr hZ using 1
  simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv,
    conjTranspose_sub, conjTranspose_one, conjTranspose_conjTranspose,
    (leftRoot_hermitian A).eq, mul_assoc]
