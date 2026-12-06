-- Prove2me | solution 1 for GlobalTheory.T.norm_dbar_form_sub_log_metric_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:22:49.05737+00:00
-- url     : https://prove2.me/submissions/97fc1690-3a3b-432c-a827-581e8aaad5c7

import Mathlib
import Definitions.hex_da.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDbarFormSubLogMetricLe
import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_47.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDbarFormSubLogMetricLeStatement
import Theorems.hex_c5.hex_45.Thm_GlobalTheory_CurveDens_norm_sq_dbar_proj_rank_two
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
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
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (G : E → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) (s : E → Fin 1 ⊕ Fin 1 → ℂ) (ξ z : E), MContDiffAt 1 G z → (∀ᶠ x in 𝓝 z, (G x).PosDef) → (∀ i, DifferentiableAt ℂ (fun x => s x i) z) → ‖dbar (fun x => form (G x) (s x) (Pi.single (Sum.inl 0) 1)) z ξ - form (G z) (s z) (Pi.single (Sum.inl 0) 1) * dbar (fun x => (Real.log (G x (Sum.inl 0) (Sum.inl 0)).re : ℂ)) z ξ‖ ^ 2 = ((G z (Sum.inl 0) (Sum.inl 0)).re * (form (G z) (s z) (s z)).re - ‖form (G z) (s z) (Pi.single (Sum.inl 0) 1)‖ ^ 2) * (Real.pi * (2 * diagVal (extTrace G z) ξ)) := by
  first | exact @GlobalTheory.CurveDens.norm_sq_dbar_proj_rank_two | exact GlobalTheory.CurveDens.norm_sq_dbar_proj_rank_two | (intros; apply GlobalTheory.CurveDens.norm_sq_dbar_proj_rank_two <;> assumption)
end _root_.GlobalTheory.T
