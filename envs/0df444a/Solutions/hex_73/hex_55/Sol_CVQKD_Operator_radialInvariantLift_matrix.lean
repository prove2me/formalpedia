-- Prove2me | solution 1 for CVQKD.Operator.radialInvariantLift_matrix
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:13.394947+00:00
-- url     : https://prove2.me/submissions/79d3db26-6098-42ef-99f8-fcff595434a5

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Theorems.hex_15.hex_df.Thm_CVQKD_Operator_radialInvariantLift_sum_prod

noncomputable section

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution {E : Type*} (F : ℝ → ℝ → E)
    (hF : ∀ x y, F x y = F y x) (A : ParameterMatrix) :
    radialInvariantLift F (A.conjTranspose*A).trace.re (Complex.normSq A.det) =
      F (singularSquareX A) (singularSquareY A) := by
  rw [trace_conjTranspose_mul_self_singularSquares, Complex.ofReal_re,
    normSq_det_eq_singularSquares, radialInvariantLift_sum_prod F hF]
