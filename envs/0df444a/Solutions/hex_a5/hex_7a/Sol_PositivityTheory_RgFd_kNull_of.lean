-- Prove2me | solution 1 for PositivityTheory.RgFd.kNull_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T03:06:36.347215+00:00
-- url     : https://prove2.me/submissions/aa68cefd-36ae-4a66-8beb-bdd912615b55

import Definitions.hex_5e.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_f1.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CKContinuous
import Theorems.hex_72.hex_0f.Thm_CompanionTheory_RgFd_kNull_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
theorem solution (hW : MomW) (hP : CoefPow) : KNull := by
  exact CompanionTheory.RgFd.kNull_of (hW) (hP)
