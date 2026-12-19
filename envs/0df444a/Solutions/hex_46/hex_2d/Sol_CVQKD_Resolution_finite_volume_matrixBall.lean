-- Prove2me | solution 1 for CVQKD.Resolution.finite_volume_matrixBall
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:54.711308+00:00
-- url     : https://prove2.me/submissions/a7877949-04ae-49ce-b085-b9d707384570

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_3e.hex_3b.Thm_CVQKD_Resolution_isBounded_matrixBall

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock
open scoped CVQKD.Resolution

theorem solution : volume matrixBall < ⊤ := by
  have : IsFiniteMeasureOnCompacts (volume : Measure ParameterMatrix) :=
    parameterMatrixFiniteMeasureOnCompacts
  exact isBounded_matrixBall.measure_lt_top
