-- Prove2me | solution 1 for GlobalTheory.HostProbe.trace_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:07:03.237042+00:00
-- url     : https://prove2.me/submissions/ce9d1a99-0c65-4c43-b2d5-a206d78b9896

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_90.hex_6e.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_W0EqOfRtEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HostProbe
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.HostProbe
theorem _root_.solution (t : ℂ) :
    Algebra.trace ℝ ℂ t = 2 * t.re ∧ Algebra.trace ℝ ℂ (Complex.I * t) = -2 * t.im := by
  simp [Algebra.trace_complex_apply]
end GlobalTheory.HostProbe
