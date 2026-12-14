-- Prove2me | solution 2 for P2M_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont___06104be5de52
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:45:31.512792+00:00
-- url     : https://prove2.me/submissions/c2ddb6c5-6dd0-44d8-9e3d-c73c0a32b168

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UpperHalfPlaneCoordinates
theorem solution : Continuous (fun p : ℝ × ℝ => Ψ p.1 p.2) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
