-- Prove2me | solution 1 for GlobalTheory.T.superconnection_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:41.72729+00:00
-- url     : https://prove2.me/submissions/04ed18d7-768b-4abd-b197-e604cd4bc8b5

import Mathlib
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry
import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
import Theorems.hex_39.hex_b3.Thm_GlobalTheory_TorsionForm_Gauge_superconn_isometry_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g n : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h h' : Pt E g → ℝ) (φ : Pt E g → ℂ) (β : Fin n → E) (u : ℝ) (s : Pt E g → Ext (n + n + g)) (P : Pt E g), IsOpen B → P ∈ cov B g → DifferentiableOn ℂ φ (cov B g) → (∀ Q ∈ cov B g, φ Q ≠ 0) → (∀ Q ∈ cov B g, 0 < h Q) → DifferentiableAt ℝ h P → IsIsometry B h h' φ → DifferentiableAt ℝ s P → superconn τ h' β u (fun Q => φ Q • s Q) P = φ P • superconn τ h β u s P := by
  first | exact @GlobalTheory.TorsionForm.Gauge.superconn_isometry_smul | exact GlobalTheory.TorsionForm.Gauge.superconn_isometry_smul | (intros; apply GlobalTheory.TorsionForm.Gauge.superconn_isometry_smul <;> assumption)
end _root_.GlobalTheory.T
