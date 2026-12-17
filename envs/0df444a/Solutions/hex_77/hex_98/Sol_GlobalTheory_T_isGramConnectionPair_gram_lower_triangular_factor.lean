-- Prove2me | solution 1 for GlobalTheory.T.isGramConnectionPair_gram_lower_triangular_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:07:29.878126+00:00
-- url     : https://prove2.me/submissions/ec2ba521-a947-488f-b89a-0f06248e6f9c

import Mathlib
import Definitions.hex_d3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramConnectionPairGramLowerTriangularFactor
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_3d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramConnectionPairGramLowerTriangularFactorStatement
import Theorems.hex_db.hex_63.Thm_GlobalTheory_ChernCalc_isGramPair_ldPart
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
theorem _root_.solution : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (ι : Type) [Finite ι] (m : ι → ℕ) (E : Fr (ratOf X) m m) (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ), IsMetricFr E H → ∀ τ, IsGramPair (atlas X σ) (gramAt E H τ) (fun y z => ldPart (gramAt E H τ y z)) := by
  first | exact @GlobalTheory.ChernCalc.isGramPair_ldPart | exact GlobalTheory.ChernCalc.isGramPair_ldPart | (intros; apply GlobalTheory.ChernCalc.isGramPair_ldPart <;> assumption)
end _root_.GlobalTheory.T
