-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.chart_hypothesis_of_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:37.743888+00:00
-- url     : https://prove2.me/submissions/ff76c507-9f45-42d5-a24f-07f8c02b5cb6

import Definitions.hex_15.hex_1e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffPderivUncurry
import Definitions.hex_21.hex_d3.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSingleSubstOfLowDegree
import Definitions.hex_78.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_ChartHypothesisOfCharacters
import Theorems.hex_bc.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_charGerm_holds
import Theorems.hex_a4.hex_69.Thm_Formalism_L2_FormalSeriesBounds_chart_hypothesis_of_character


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.Pj NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (h : CharacterHypothesisCharts Xo c) : CharacterHypothesisAllCharts Xo c :=
  chart_hypothesis_of_character Xo c charGerm_holds h
end Formalism.L2.FormalSeriesBounds
