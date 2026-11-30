-- Prove2me | solution 1 for PI.Bochner.ofR_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:20.267621+00:00
-- url     : https://prove2.me/submissions/dbbf4d59-2ffd-4ad2-83e3-44f00f8dfbf1

import Mathlib
import Definitions.hex_f1.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_StepGelfand
import Definitions.hex_1f.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_RMKComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate ComplexOrder CompactlySupported
open PI PI.Bochner
variable {X : Type*} [TopologicalSpace X]
namespace PI.Bochner
theorem _root_.solution (g h : C(X, ℝ)) : ofR (g + h) = ofR g + ofR h := by
  ext x
  simp
end PI.Bochner
