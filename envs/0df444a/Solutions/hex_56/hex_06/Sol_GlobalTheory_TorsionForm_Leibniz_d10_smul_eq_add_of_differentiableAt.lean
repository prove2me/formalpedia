-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.d10_smul_eq_add_of_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:49.72324+00:00
-- url     : https://prove2.me/submissions/48739e20-8471-43d2-8a4b-868520ce3b25

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
import Theorems.hex_30.hex_09.Thm_GlobalTheory_TorsionForm_Leibniz_fderiv_fsmul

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
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
  GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Leibniz
theorem _root_.solution {c : Pt E g → ℂ} {r : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hc : DifferentiableAt ℝ c P) (hr : DifferentiableAt ℝ r P) (w : Pt E g) :
    d10 (fun Q => c Q • r Q) P w = c P • d10 r P w + d10 c P w • r P := by
  simp only [d10, fderiv_fsmul hc hr, smul_eq_mul]
  module
end GlobalTheory.TorsionForm.Leibniz
