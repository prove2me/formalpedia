-- Prove2me | solution 1 for GlobalTheory.T.dbar_gauge_reframe_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:01:47.061723+00:00
-- url     : https://prove2.me/submissions/2967127e-6ebb-49e9-9a11-d515b824fa25

import Mathlib
import Definitions.hex_5b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarGaugeReframeCompat
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_37.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarGaugeReframeCompatStatement
import Theorems.hex_8a.hex_cb.Thm_GlobalTheory_TorsionForm_Gauge_dbarV_gauge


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
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → DifferentiableOn ℝ s (cov B g) → ∀ P ∈ cov B g, dbarV (gauge n τ γ s) P = frameAt n τ γ P.1 (dbarV s (reframe τ γ P)) := by
  first | exact @GlobalTheory.TorsionForm.Gauge.dbarV_gauge | exact GlobalTheory.TorsionForm.Gauge.dbarV_gauge | (intros; apply GlobalTheory.TorsionForm.Gauge.dbarV_gauge <;> assumption)
end _root_.GlobalTheory.T
