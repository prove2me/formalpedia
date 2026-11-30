-- Prove2me | solution 1 for GlobalTheory.ExpPiecesCheck.three_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:08:05.996286+00:00
-- url     : https://prove2.me/submissions/0e4157b2-5f6b-4c07-b47c-8d795d2ec0db

import Mathlib
import Definitions.hex_5c.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpChartOf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_0f.hex_7a.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqH
import Definitions.hex_46.hex_1e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeBeta
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_9e.hex_81.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FramePointsTrunc
import Theorems.hex_38.hex_60.Thm_GlobalTheory_ExpPiecesCheck_linEig
import Theorems.hex_8d.hex_63.Thm_GlobalTheory_ExpPiecesCheck_expChartOf
import Theorems.hex_61.hex_5e.Thm_GlobalTheory_ExpPiecesCheck_commonCoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpPiecesCheck
namespace GlobalTheory.ExpPiecesCheck
theorem _root_.solution : ExpChartOfSt ∧ LinEigSt ∧ CommonCocSt := ⟨expChartOf, linEig, commonCoc⟩
end GlobalTheory.ExpPiecesCheck
