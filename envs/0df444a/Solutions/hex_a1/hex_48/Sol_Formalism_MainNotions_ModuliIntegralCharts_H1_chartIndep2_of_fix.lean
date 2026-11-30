-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:58:06.913447+00:00
-- url     : https://prove2.me/submissions/ff3cd13c-bdd1-4b6c-8844-448f05cf7814

import Definitions.hex_96.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerb
import Definitions.hex_0f.hex_72.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpOfPf
import Definitions.hex_c7.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEigPf
import Definitions.hex_30.hex_4d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerbB
import Theorems.hex_da.hex_c2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_frFixB_of
import Theorems.hex_e7.hex_29.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_verb
import Theorems.hex_0f.hex_01.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_linEigSt_holds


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.TB
open scoped ComplexConjugate
open Matrix
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hTr : ChartIndepTruncSt) (hFix : FrTruncFixSt) (hGerm : GermFixSt) (hInv : HarmInvSt) :
    ChartIndepSt2 :=
  chartIndep2_verb hTr (frFixB_of hFix linEigSt_holds) hGerm hInv
end Formalism.MainNotions.ModuliIntegralCharts.H1
