-- Prove2me | solution 1 for GlobalTheory.T.contDiffOn_superconn_of_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:43:08.319437+00:00
-- url     : https://prove2.me/submissions/963c9586-f4cd-4622-aeb2-8b1f95b76e95

import Mathlib
import Definitions.hex_a7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriod
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriodStatement
import Theorems.hex_09.hex_9d.Thm_GlobalTheory_TorsionForm_SuperconnSmoothCov_superconn_contDiffOn_cov


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) → ContDiffOn ℝ ∞ (superconn τ h β u s) (cov B g) := by
  first | exact @GlobalTheory.TorsionForm.SuperconnSmoothCov.superconn_contDiffOn_cov | exact GlobalTheory.TorsionForm.SuperconnSmoothCov.superconn_contDiffOn_cov | (intros; apply GlobalTheory.TorsionForm.SuperconnSmoothCov.superconn_contDiffOn_cov <;> assumption)
end _root_.GlobalTheory.T
