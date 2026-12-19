-- Prove2me | solution 1 for CVQKD.Discrete.OpticalTilt.D_pos
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:46:55.218677+00:00
-- url     : https://prove2.me/submissions/fefe1a5e-a796-4b68-867d-8ff1feae3bbc

import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_06.hex_15.Def_CVQKD_Discrete_Protocol_TiltGeometry
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_23.hex_54.Thm_CVQKD_Discrete_OpticalTilt_image

noncomputable section

/-! Jacobian on the actual matrix space, including the fourth power in
the invariant density. The image may leave the cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable (T : OpticalTilt)
open CVQKD.Discrete.OpticalTilt

theorem solution {X : ParameterMatrix} (hx : X ∈ matrixBall) : 0 < T.D X :=
  div_pos (mul_pos T.J_pos (normalizingDeterminant_pos_of_mem (T.image hx)))
    (normalizingDeterminant_pos_of_mem hx)
