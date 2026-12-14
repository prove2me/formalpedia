-- Prove2me | solution 2 for UpperTheory.Esk.HalfPlaneMeasureLemmas.meas_rho
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:25:51.997471+00:00
-- url     : https://prove2.me/submissions/56f0fd94-9f0c-4952-b4a8-33fa38511473

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HalfPlaneMeasureLemmas
open UpperTheory.Esk
theorem solution : Measurable (fun z : P => rho (val z)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold rho; try unfold val; first | fun_prop | continuity | measurability | simp_all | aesop)
