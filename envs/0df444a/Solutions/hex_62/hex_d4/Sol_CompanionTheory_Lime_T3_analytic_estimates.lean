-- Prove2me | solution 1 for CompanionTheory.Lime.T3.analytic_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:48.873793+00:00
-- url     : https://prove2.me/submissions/9b1418cb-17b6-4440-bc67-3d91f553fef3

import Definitions.hex_2b.hex_20.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_DerivativeUpperBound
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Theorems.hex_33.hex_bf.Thm_CompanionTheory_Lime_T3_lipschitz_estimate
import Theorems.hex_b7.hex_d4.Thm_CompanionTheory_Lime_T3_decay_estimate
import Theorems.hex_13.hex_3f.Thm_CompanionTheory_Lime_T3_derivative_upper_bound
import Theorems.hex_21.hex_8b.Thm_CompanionTheory_Lime_T3_h_integrability
import Theorems.hex_35.hex_4c.Thm_CompanionTheory_Lime_T3_integral_ratio_bound
import Theorems.hex_5b.hex_e0.Thm_CompanionTheory_Lime_T3_volume_ratio_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM)
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
namespace CompanionTheory.Lime.T3
theorem _root_.solution : Analysis := ⟨volume_ratio_bound, decay_estimate, integral_ratio_bound, h_integrability, derivative_upper_bound, lipschitz_estimate⟩
end CompanionTheory.Lime.T3
