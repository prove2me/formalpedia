-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.nuFinAt_of_chartEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:18.968138+00:00
-- url     : https://prove2.me/submissions/03607291-c51a-45e9-84e6-058608a3a554

import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_ea.hex_51.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTieSat
import Theorems.hex_95.hex_8b.Thm_Formalism_L2_Pj_SaturatedCharts_saturation_charts_holds
import Theorems.hex_a8.hex_7b.Thm_Formalism_L2_Pj_nuFinAt_of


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
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2.Indef.Tree.DepthTie
theorem _root_.solution {D : D7} (T : Core D) (hp : T.Q.Pins) (Dd : DepData D.host.E) [StarRing (𝓞 D.host.E)]
    (hL : LawsPi T Dd) (hE : ∀ j, InR D j → IntChartEx (T.Q.Xo j) T.Q.c) : NuFinAt T Dd :=
  nuFinAt_of T hp Dd hL.wts hE (fun j _ => Formalism.L2.Pj.SaturatedCharts.saturation_charts_holds (T.Q.Xo j) T.Q.c)
end Formalism.L2.Indef.Tree.DepthTie
