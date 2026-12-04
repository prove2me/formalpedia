-- Prove2me | solution 1 for GlobalTheory.ThetaSumDescent.evR_frBor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:14:59.002513+00:00
-- url     : https://prove2.me/submissions/4c7988d1-bd1b-440a-8210-6a45ff58ca17

import Mathlib
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOneClassSeriesDescends
import Definitions.hex_c2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueLinearInPolynomial
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Theorems.hex_84.hex_94.Thm_GlobalTheory_Frames_allTest_of_secBaseChange
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_borDesc_and_wtField
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.CoverDescent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaSumDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
namespace GlobalTheory.ThetaSumDescent
theorem _root_.solution {a : (E →+* ℂ) × ℕ → ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n) {k : Type} [Field k] [Algebra c.F k]
    {t : Ix Dw → kˣ} {y y' : FrPt Xo c k} (h : FrBor t y y') :
    evR Xo c f y' = wchar (ex Dw a n) t * evR Xo c f y := by
  have hAT := GlobalTheory.Frames.allTest_of_secBaseChange GlobalTheory.firstFiveLaws.1.secBaseChange E H Dw l Xo c
  exact (GlobalTheory.borDesc_and_wtField E H Dw l Xo c).2 a n f hf k t y y' (hAT k y) (hAT k y') h
end GlobalTheory.ThetaSumDescent
