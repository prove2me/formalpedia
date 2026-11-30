-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.isHomogeneous_lex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:16.094443+00:00
-- url     : https://prove2.me/submissions/1f47d483-2727-4ab9-b95a-55c60bc9df81

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
import Theorems.hex_09.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_mem_lex_of_mem
import Theorems.hex_d8.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_span_forms_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {P : Ideal (MRingOver F ι)}
    (hP : P.IsHomogeneous (weightedHomogeneousSubmodule F (mw (ι := ι)))) :
    P.IsHomogeneous (weightedHomogeneousSubmodule F (fun p => lexDeg (mw (ι := ι) p))) := by
  rw [span_forms_eq hP]
  apply Ideal.homogeneous_span
  rintro x ⟨-, d, hd⟩
  exact ⟨lexDeg d, mem_lex_of_mem hd⟩
end ReciprocityTheory.ChartRestriction.G.AI.I1
