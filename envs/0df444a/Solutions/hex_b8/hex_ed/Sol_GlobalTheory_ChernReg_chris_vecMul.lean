-- Prove2me | solution 1 for GlobalTheory.ChernReg.chris_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:13.307455+00:00
-- url     : https://prove2.me/submissions/22431bfa-0cde-4daa-8dc1-064eb9c9a3e2

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open AlgebraicGeometry CategoryTheory Matrix MeasureTheory Set Complex
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates GlobalTheory.CxPts GlobalTheory.ShFam
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}
namespace GlobalTheory.ChernReg
theorem _root_.solution {b : V d → Matrix (Fin d) (Fin d) ℂ} {z : V d} (h : IsUnit (b z).det) (ξ : V d) :
    (christoffel b z ξ).ofLp ᵥ* b z = ξ.ofLp ᵥ* Matrix.of fun k l => del (fun v => b v k l) z ξ := by
  rw [christoffel, WithLp.ofLp_toLp, vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]
end GlobalTheory.ChernReg
