-- Prove2me | solution 1 for GlobalTheory.T.isGramConnectionPair_of_two_flagged_metrics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:44:39.37739+00:00
-- url     : https://prove2.me/submissions/8c4876d9-fb07-4748-9590-c88156d5720c

import Mathlib
import Definitions.hex_f9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramConnectionPairOfTwoFlaggedMetrics
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_87.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramConnectionPairOfTwoFlaggedMetricsStatement
import Theorems.hex_a9.hex_f7.Thm_GlobalTheory_ChernCalc_isGramPair_of_isMetricFr
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (ι : Type) [Finite ι] (m k : ι → ℕ) (E : Fr (ratOf X) m k) (H H' : Mat m X.Fn → CxPts X.str σ → Mat m ℂ), IsMetricFr E H → IsMetricFr E H' → ∀ τ, IsGramPair (atlas X σ) (gramAt E H τ) (gramAt E H' τ) := by
  first | exact @GlobalTheory.ChernCalc.isGramPair_of_isMetricFr | exact GlobalTheory.ChernCalc.isGramPair_of_isMetricFr | (intros; apply GlobalTheory.ChernCalc.isGramPair_of_isMetricFr <;> assumption)
end _root_.GlobalTheory.T
