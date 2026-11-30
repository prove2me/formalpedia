-- Prove2me | solution 1 for GlobalTheory.ModuliProbe.two_mul_half_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:18:52.575299+00:00
-- url     : https://prove2.me/submissions/0eec7655-d29f-4ffd-b02c-2dd389dc32e3

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ModuliProbe
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ModuliProbe
theorem _root_.solution : 2 * (Module.finrank ℚ E / 2) = Module.finrank ℚ E := by
  have h1 := Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E
  have h2 : Module.finrank (maximalRealSubfield E) E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
  rw [h2] at h1
  omega
end GlobalTheory.ModuliProbe
