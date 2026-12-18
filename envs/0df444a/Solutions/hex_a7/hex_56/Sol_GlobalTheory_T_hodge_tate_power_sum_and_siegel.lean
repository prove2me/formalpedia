-- Prove2me | solution 1 for GlobalTheory.T.hodge_tate_power_sum_and_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T07:25:42.161789+00:00
-- url     : https://prove2.me/submissions/f8ad7e41-e569-409d-9939-dab2db7f718c

import Mathlib
import Definitions.hex_9d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePowerSumAndSiegel
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ae.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePowerSumAndSiegelStatement
import Theorems.hex_72.hex_d3.Thm_GlobalTheory_WholeHT_hodge_tate_power_sum_siegel_read


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → RegularAlteration → ScholzeWeinsteinB → OnObj fun _ O _ _ _ _ => PrimeLocalSplitCondition O.Y ∧ SiegRead O.Y := by
  first | exact @GlobalTheory.WholeHT.hodge_tate_power_sum_siegel_read | exact GlobalTheory.WholeHT.hodge_tate_power_sum_siegel_read | (intros; apply GlobalTheory.WholeHT.hodge_tate_power_sum_siegel_read <;> assumption)
end _root_.GlobalTheory.T
