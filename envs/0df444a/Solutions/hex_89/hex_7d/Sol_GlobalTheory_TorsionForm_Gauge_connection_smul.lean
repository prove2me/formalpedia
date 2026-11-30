-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.connection_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:31:41.182472+00:00
-- url     : https://prove2.me/submissions/e6b19902-deec-48ea-a2dd-1f6779d27d39

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_TorsionForm_Gauge_d10_smul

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution (h : Pt E g → ℝ) {ρ : Pt E g → ℂ} {s : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hρ : DifferentiableAt ℝ ρ P) (hs : DifferentiableAt ℝ s P) (v : Pt E g) :
    pointDifference h (fun Q => ρ Q • s Q) P v = ρ P • pointDifference h s P v + d10 ρ P v • s P := by
  simp only [pointDifference, d10_smul hρ hs]
  module
end GlobalTheory.TorsionForm.Gauge
