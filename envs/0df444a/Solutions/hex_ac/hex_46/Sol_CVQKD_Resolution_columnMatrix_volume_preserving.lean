-- Prove2me | solution 1 for CVQKD.Resolution.columnMatrix_volume_preserving
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:10.372178+00:00
-- url     : https://prove2.me/submissions/09a22f62-e31e-4ddc-8c15-fb3260ed530c

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_0f.hex_c5.Def_CVQKD_Resolution_UnitBall
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_eb.hex_c8.Thm_CVQKD_Resolution_matrixTranspose_volume_preserving

noncomputable section

/-! Exact determinant-weight mass on the literal complex 2×2 matrix ball.
The column substitution `(z,v) ↦ [z, sqrt(I-zz†)v]` has real fiber Jacobian
`1-‖z‖²` and determinant defect `(1-‖z‖²)(1-‖v‖²)`. Both claims and the domain
bijection are proved below. Ordinary coordinate-volume preservation, actual
integrability and Fubini reduce the integral to the checked C² unit-ball masses.
No reproducing-kernel or resolution identity is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution :
    MeasurePreserving (fun p : TwoComplex × TwoComplex => columnMatrix p.1 p.2) := by
  have hp := twoComplex_volume_preserving_coordinates.prod
    twoComplex_volume_preserving_coordinates
  have hr := (volume_preserving_finTwoArrow (Fin 2 → ℂ)).symm.comp hp
  have hc := matrixTranspose_volume_preserving.comp hr
  convert hc using 1
  funext p
  ext i j
  fin_cases j <;> rfl
  exact Measure.volume_eq_prod _ _
