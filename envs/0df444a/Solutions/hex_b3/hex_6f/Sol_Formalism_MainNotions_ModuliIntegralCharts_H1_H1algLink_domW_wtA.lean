-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink.domW_wtA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:27:49.31366+00:00
-- url     : https://prove2.me/submissions/41d9072d-ac44-4a51-8d44-b087839731fc

import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_b6.hex_76.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorSt
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Theorems.hex_58.hex_bc.Thm_Formalism_L2_Pj_partitionExtendByZero_antitone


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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink
open Formalism.L2.Pj.Crude
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))
variable {D : D7}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink
theorem _root_.solution {j : ℕ} {Hh : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum Hh)
    (w : WeightFamilies.Wt D j) : DomW Dw (wtA w) := by
  intro τ i i' hii
  unfold wtA
  refine Finset.sum_le_sum fun t _ => add_le_add ?_ ?_
  · split_ifs
    · exact partitionExtendByZero_antitone (w.aPlus_antitone t) hii
    · exact le_rfl
  · split_ifs
    · exact partitionExtendByZero_antitone (w.aM_anti t) hii
    · exact le_rfl
end Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink
