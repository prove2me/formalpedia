-- Prove2me | solution 1 for CVQKD.Resolution.mixed_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:15.175604+00:00
-- url     : https://prove2.me/submissions/1d5be76b-44f6-4bc8-9d10-836eab533454

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_87.hex_e9.Thm_CVQKD_Resolution_mixed_det_ne_zero

noncomputable section

open Matrix Polynomial PowerSeries
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock CVQKD.FockKernelSeries

theorem solution (A B : ParameterMatrix)
    (hA : A ∈ matrixBall) (hB : B ∈ matrixBall) :
    IsUnit (1 - A.conjTranspose * B) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mixed_det_ne_zero A B hA hB))
