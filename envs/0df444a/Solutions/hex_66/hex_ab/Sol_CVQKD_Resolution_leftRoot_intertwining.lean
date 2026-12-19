-- Prove2me | solution 1 for CVQKD.Resolution.leftRoot_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:11.681228+00:00
-- url     : https://prove2.me/submissions/e6b315b8-b218-4e48-8bef-7ca88e5dcca1

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_54.hex_fd.Thm_CVQKD_Resolution_defect_sqrt_intertwining

noncomputable section

open Matrix Polynomial PowerSeries
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock CVQKD.FockKernelSeries

theorem solution (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    leftRoot A * A = A * rightRoot A := by
  apply defect_sqrt_intertwining A hA.posSemidef
  have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
  simpa [matrixBall] using h.posSemidef
