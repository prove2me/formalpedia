-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.vMinus_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:45:55.435917+00:00
-- url     : https://prove2.me/submissions/b4b1321d-cfec-4cf1-9b23-0ea1fbeab422

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Theorems.hex_ca.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Tw_cRoot_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution (p : ℕ) : vMinus p 0 ^ 2 + (p : ℂ) * vMinus p 1 ^ 2 = 0 := by
  simp [vMinus, cRoot_sq]
end GlobalTheory.CompanionTheory.Ar.Tw
