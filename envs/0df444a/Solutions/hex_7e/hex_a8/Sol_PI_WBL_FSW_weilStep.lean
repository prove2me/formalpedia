-- Prove2me | solution 1 for PI.WBL.FSW.weilStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:31:16.311966+00:00
-- url     : https://prove2.me/submissions/32febf74-c2f0-4515-8583-ccbb1dee5142

import Definitions.hex_76.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSStatements
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
import Definitions.hex_da.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSWeil
import Theorems.hex_4b.hex_06.Thm_PI_WBL_FSW_measurable_psiMap
import Theorems.hex_0b.hex_15.Thm_PI_WBL_FSW_gHyp_sfinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.WBL PI.WBL.FSW
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}
namespace PI.WBL.FSW
theorem _root_.solution : WeilStep := by
  intro k r H _ _ _ Wp _ _ _ _ z π μW μN μG ν σ hG F hF
  obtain ⟨hWs, hNs, hνs, hmap⟩ := gHyp_sfinite hG
  subst hmap
  have hFm := hF.aestronglyMeasurable
  have hI := (integrable_map_measure hFm measurable_psiMap.aemeasurable).1 hF
  refine ⟨hI.prod_right_ae, hI.integral_prod_left, ?_⟩
  rw [integral_map measurable_psiMap.aemeasurable hFm, integral_prod (fun w => F (Matrix.of (psiMap w))) hI]
  rfl
end PI.WBL.FSW
