-- Prove2me | solution 1 for GlobalTheory.T.lower_bound_log_ratio_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:14.510724+00:00
-- url     : https://prove2.me/submissions/f0587e1d-d2b3-4a6f-af26-e9197a3d7631

import Mathlib
import Definitions.hex_d4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioUnit
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_28.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioUnitStatement
import Theorems.hex_20.hex_c9.Thm_GlobalTheory_boundary_lower_bound_numerical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ C : ℝ, 1 ≤ C → ∃ C' : ℝ, ∀ B s x h : ℝ, 2 ≤ B → 0 < s → s ≤ 1 → -C ≤ x → s * x - C * Real.log (2 + C + x) - C * Real.log (B / s) - C ≤ h → -(C' * Real.log (B / s)) ≤ h := by
  first | exact @GlobalTheory.boundary_lower_bound_numerical | exact GlobalTheory.boundary_lower_bound_numerical | (intros; apply GlobalTheory.boundary_lower_bound_numerical <;> assumption)
end _root_.GlobalTheory.T
