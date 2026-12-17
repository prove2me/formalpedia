-- Prove2me | solution 1 for GlobalTheory.T.ddcLeviForm_eq_zero_of_complexLine_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:09.186693+00:00
-- url     : https://prove2.me/submissions/235a7ca4-e086-4e88-9e87-ad76c62a7364

import Mathlib
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLeviFormEqZeroOfComplexLineInvariant
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLeviFormEqZeroOfComplexLineInvariantStatement
import Theorems.hex_3f.hex_71.Thm_GlobalTheory_ddc_eq_zero_of_invariant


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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (u : V n → ℝ) (z ξ η : V n), ContDiffAt ℝ 2 u z → (∀ (x : V n) (c : ℂ), u (x + c • ξ) = u x) → ddc u z ξ η = 0 ∧ ddc u z η ξ = 0 := by
  first | exact @GlobalTheory.ddc_eq_zero_of_invariant | exact GlobalTheory.ddc_eq_zero_of_invariant | (intros; apply GlobalTheory.ddc_eq_zero_of_invariant <;> assumption)
end _root_.GlobalTheory.T
