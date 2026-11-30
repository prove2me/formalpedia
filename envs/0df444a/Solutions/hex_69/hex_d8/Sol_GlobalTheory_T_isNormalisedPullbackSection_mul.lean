-- Prove2me | solution 1 for GlobalTheory.T.isNormalisedPullbackSection_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:28:08.091125+00:00
-- url     : https://prove2.me/submissions/890772ec-4980-4029-9901-8a5e9b837b73

import Mathlib
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMul
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMulStatement
import Theorems.hex_ba.hex_2e.Thm_GlobalTheory_PullComp_pulls_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (S : Type) [CommRing S] (x : Sp S ⟶ Xo.X) (a b : 𝓞 E) (k k' k'' : ℕ) (F : SecN Xo x k) (F' : SecN Xo x k') (F'' : SecN Xo x k''), Pulls Xo a F F' → Pulls Xo b F' F'' → Pulls Xo (a * b) F F'' := by
  first | exact @GlobalTheory.PullComp.pulls_mul | exact GlobalTheory.PullComp.pulls_mul | (intros; apply GlobalTheory.PullComp.pulls_mul <;> assumption)
end _root_.GlobalTheory.T
