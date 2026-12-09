-- Prove2me | solution 1 for GlobalTheory.ChernReg.jet_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T06:51:50.018327+00:00
-- url     : https://prove2.me/submissions/ae029e81-4460-4583-9a68-5e750a43e60a

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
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
variable (b : V d → Matrix (Fin d) (Fin d) ℂ)
theorem solution : jet b 1 = Prod.snd := by
  funext q
  show del Prod.fst q _ = q.2
  rw [del_eq_fderiv (differentiableAt_fst), (hasFDerivAt_fst (𝕜 := ℂ)).fderiv]
  rfl
