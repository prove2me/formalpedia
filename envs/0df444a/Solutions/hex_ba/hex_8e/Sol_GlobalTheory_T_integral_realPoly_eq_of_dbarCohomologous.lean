-- Prove2me | solution 1 for GlobalTheory.T.integral_realPoly_eq_of_dbarCohomologous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T11:13:13.454749+00:00
-- url     : https://prove2.me/submissions/6c1522c6-079c-407a-bec5-7aa5097db3cd

import Mathlib
import Definitions.hex_fb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRealPolyEqOfDbarCohomologous
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_20.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRealPolyEqOfDbarCohomologousStatement
import Theorems.hex_48.hex_00.Thm_GlobalTheory_ChernCalc_integral_evalF_of_dbarCoh
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral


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
theorem _root_.solution : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (n : ℕ) (A : HolAtlas M n) (ι : Type) (w w' : ι → A.Pt → Ev n), (∀ i, DbarCoh A (w i) (w' i)) → ∀ P : MvPolynomial ι ℝ, A.integral (evalF A w P) = A.integral (evalF A w' P) := by
  first | exact @GlobalTheory.ChernCalc.integral_evalF_of_dbarCoh | exact GlobalTheory.ChernCalc.integral_evalF_of_dbarCoh | (intros; apply GlobalTheory.ChernCalc.integral_evalF_of_dbarCoh <;> assumption)
end _root_.GlobalTheory.T
