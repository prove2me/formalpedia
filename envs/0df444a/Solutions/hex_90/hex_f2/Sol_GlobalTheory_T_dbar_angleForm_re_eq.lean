-- Prove2me | solution 1 for GlobalTheory.T.dbar_angleForm_re_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:27:02.858483+00:00
-- url     : https://prove2.me/submissions/0da53fb9-c03e-4184-870a-556c074f5ab4

import Mathlib
import Definitions.hex_8a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAngleFormReEq
import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_57.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAngleFormReEqStatement
import Theorems.hex_c1.hex_7e.Thm_GlobalTheory_CurveDens_re_dbar_angleForm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (n : ℕ) (a a' : E → ℝ) (q : E → ℂ) (ξ z : E), ContDiffAt ℝ 2 a z → ContDiffAt ℝ 2 a' z → ContDiffAt ℝ 2 q z → 0 < a z → 0 < a' z → (dbar (angleForm n a a' q ξ) z ξ).re = (n + 1) * (‖q z‖ ^ 2 / (a z * a' z)) ^ n * ((‖del q z ξ - q z * del (fun x => (Real.log (a' x) : ℂ)) z ξ‖ ^ 2 - ‖dbar q z ξ - q z * dbar (fun x => (Real.log (a x) : ℂ)) z ξ‖ ^ 2) / (a z * a' z)) + (‖q z‖ ^ 2 / (a z * a' z)) ^ (n + 1) * ((leviForm (fun x => Real.log (a x)) z ξ ξ).re - (leviForm (fun x => Real.log (a' x)) z ξ ξ).re) := by
  first | exact @GlobalTheory.CurveDens.re_dbar_angleForm | exact GlobalTheory.CurveDens.re_dbar_angleForm | (intros; apply GlobalTheory.CurveDens.re_dbar_angleForm <;> assumption)
end _root_.GlobalTheory.T
