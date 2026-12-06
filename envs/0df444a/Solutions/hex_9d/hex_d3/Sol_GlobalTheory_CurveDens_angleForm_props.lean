-- Prove2me | solution 1 for GlobalTheory.CurveDens.angleForm_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:25:36.165466+00:00
-- url     : https://prove2.me/submissions/a3668f26-806f-4aca-af07-b31d5c21271a

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_82.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtDelApply
import Theorems.hex_ec.hex_1e.Thm_GlobalTheory_CurveDens_angleForm_smul
import Theorems.hex_df.hex_19.Thm_GlobalTheory_CurveDens_contDiffAt_angleForm
import Theorems.hex_96.hex_82.Thm_GlobalTheory_CurveDens_angleForm_comp_holo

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveDens
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
namespace GlobalTheory.CurveDens
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (n : ℕ) (a a' : E → ℝ) (q : E → ℂ) (ξ z : E), (∀ c : ℂ, angleForm n a a' q (c • ξ) z = c * angleForm n a a' q ξ z) ∧ (ContDiffAt ℝ 2 a z → ContDiffAt ℝ 2 a' z → ContDiffAt ℝ 2 q z → 0 < a z → 0 < a' z → ContDiffAt ℝ 1 (angleForm n a a' q ξ) z) ∧ ∀ φ : E → E, DifferentiableAt ℂ φ z → DifferentiableAt ℝ a (φ z) → DifferentiableAt ℝ a' (φ z) → DifferentiableAt ℝ q (φ z) → 0 < a (φ z) → 0 < a' (φ z) → angleForm n (fun x => a (φ x)) (fun x => a' (φ x)) (fun x => q (φ x)) ξ z = angleForm n a a' q (fderiv ℂ φ z ξ) (φ z) :=
  fun _ _ _ _ _ n a a' q ξ z => ⟨angleForm_smul n a a' q ξ z,
    fun ha ha' hq h0 h0' => contDiffAt_angleForm n ξ ha ha' hq h0 h0',
    fun φ hφ ha ha' hq h0 h0' => angleForm_comp_holo n a a' q ξ z φ hφ ha ha' hq h0 h0'⟩
end GlobalTheory.CurveDens
