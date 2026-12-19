-- Prove2me | solution 1 for CVQKD.Resolution.differentiableOn_ballMap
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:03.684604+00:00
-- url     : https://prove2.me/submissions/9fa1d96e-8032-4f4f-b19a-5924680a3a67

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_2f.hex_b8.Thm_CVQKD_Resolution_hasFDerivAt_ballMap

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    DifferentiableOn ℂ (ballMap A) matrixBall :=
  fun Z hZ => (hasFDerivAt_ballMap A Z hA hZ).differentiableAt.differentiableWithinAt
