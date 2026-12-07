-- Prove2me | solution 1 for GlobalTheory.T.explicit_arithmetic_hilbertSamuel_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:44:10.940647+00:00
-- url     : https://prove2.me/submissions/c5c17bdd-fa14-41a3-b6b4-dbc1d6de642b

import Mathlib
import Definitions.hex_b6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExplicitArithmeticHilbertSamuelBound
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_29.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExplicitArithmeticHilbertSamuelBoundStatement
import Theorems.hex_2b.hex_27.Thm_GlobalTheory_HSShortTop_geoBound_of_abstract


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Quoted → BertiniNF → HeightTie → SlopeBound → GeoBound := by
  first | exact @GlobalTheory.HSShortTop.geoBound_of_abstract | exact GlobalTheory.HSShortTop.geoBound_of_abstract | (intros; apply GlobalTheory.HSShortTop.geoBound_of_abstract <;> assumption)
end _root_.GlobalTheory.T
