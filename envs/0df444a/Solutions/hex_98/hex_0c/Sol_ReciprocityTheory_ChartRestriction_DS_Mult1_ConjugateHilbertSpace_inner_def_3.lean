-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace.inner_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:54:23.299248+00:00
-- url     : https://prove2.me/submissions/7870e3e5-0412-43d0-9dcc-999b2fa2eb36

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
theorem solution (x y : Cj H) : ⟪x, y⟫_ℂ = ⟪(ofCj y : H), ofCj x⟫_ℂ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold ofCj; first | rfl | simp_all | ring | omega | grind | aesop)
