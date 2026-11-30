-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.d10_comp_fst_eq_of_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:46.04596+00:00
-- url     : https://prove2.me/submissions/617e4b15-7d9d-4885-879f-079ae678eb9a

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
import Theorems.hex_53.hex_5a.Thm_GlobalTheory_TorsionForm_Leibniz_fderiv_fst_comp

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
theorem _root_.solution {ψ : E → ℂ} {P : Pt E g} (hψ : DifferentiableAt ℝ ψ P.1) (w : Pt E g) :
    d10 (fun Q : Pt E g => ψ Q.1) P w = d10 ψ P.1 w.1 := by
  simp only [d10, fderiv_fst_comp hψ, Prod.smul_fst]
end GlobalTheory.TorsionForm.Leibniz
