-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FF.places_form_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:35.496655+00:00
-- url     : https://prove2.me/submissions/ca3e02ee-d0df-4403-abc8-4b21c31a2208

import Mathlib
import Definitions.hex_23.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_InhConj
import Definitions.hex_e4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FunctionFieldCurveExists
import Theorems.hex_20.hex_49.Thm_PositivityTheory_HtPt_Cc_inh_ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FF
namespace GlobalTheory.CompanionTheory.Ar.FF
theorem _root_.solution : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [GroundTheory.FunctionField.IsFunctionField k K], ∃ C : ACurve K, IsFFCurve k C ∧ Nonempty C.I ∧ ∀ i (x : K), IsAlgebraic k x → C.v i x ≤ 1 :=
  @PositivityTheory.HtPt.Cc.inh_ff
end GlobalTheory.CompanionTheory.Ar.FF
