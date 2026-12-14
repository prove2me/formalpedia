-- Prove2me | solution 3 for UpperTheory.Esk.KappaIntegralLemmas.meas_abs_im
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:45:28.517042+00:00
-- url     : https://prove2.me/submissions/e4fcd1cb-d23b-46d6-8ca6-87463db6585e

import Mathlib
import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_3c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfKapInt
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
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KappaIntegralLemmas
open UpperTheory.Esk
theorem solution : Measurable fun x : P => |x.1.im| := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
