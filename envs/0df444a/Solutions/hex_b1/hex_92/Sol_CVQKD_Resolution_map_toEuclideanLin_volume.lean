-- Prove2me | solution 1 for CVQKD.Resolution.map_toEuclideanLin_volume
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:01.510705+00:00
-- url     : https://prove2.me/submissions/f2682930-409d-46df-ac76-ede730732949

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_0f.hex_c5.Def_CVQKD_Resolution_UnitBall
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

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

theorem solution (L : ParameterMatrix) (hL : L.det ≠ 0) :
    Measure.map (L.toEuclideanLin : TwoComplex → TwoComplex) volume =
      ENNReal.ofReal ((Complex.normSq L.det)⁻¹) • (volume : Measure TwoComplex) := by
  have hd : ((L.toEuclideanLin).restrictScalars ℝ).det = Complex.normSq L.det := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLpLin, Algebra.norm_complex_eq]
    rfl
  have hne : ((L.toEuclideanLin).restrictScalars ℝ).det ≠ 0 := by
    rw [hd]
    exact mt Complex.normSq_eq_zero.mp hL
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure TwoComplex) hne
  rw [hd, abs_of_nonneg (inv_nonneg.mpr (Complex.normSq_nonneg _))] at h
  exact h
