-- Prove2me | solution 1 for CVQKD.Operator.matrixBall_iff_singularSquares
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:07.971113+00:00
-- url     : https://prove2.me/submissions/fa394f90-e655-409e-b9be-702106518798

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (A : ParameterMatrix) :
    A ∈ matrixBall ↔ singularSquareX A < 1 ∧ singularSquareY A < 1 := by
  constructor
  · intro hA
    exact ⟨squaredSingularValue_lt_one A hA 0,squaredSingularValue_lt_one A hA 1⟩
  · rintro ⟨hx,hy⟩
    rw [matrixBall_eq_trace_det]
    change 0 < (1-A*A.conjTranspose).trace.re ∧ 0 < normalizingDeterminant A
    have ht := trace_scalar_defect_singularSquares 1 A
    simp only [Complex.ofReal_one, one_smul] at ht
    rw [ht]
    exact ⟨add_pos (sub_pos.mpr hx) (sub_pos.mpr hy),
      mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)⟩
