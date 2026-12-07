-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:40.585033+00:00
-- url     : https://prove2.me/submissions/26a2260c-497c-4c7f-b8b8-108f64000de5

import Mathlib
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_6d.hex_c3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem solution (c : ℂ) (x : Cj H) : c • x = toCj (conj c • ofCj x) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
