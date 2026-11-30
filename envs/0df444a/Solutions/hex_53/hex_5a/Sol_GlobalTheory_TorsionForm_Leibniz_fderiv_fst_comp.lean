-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.fderiv_fst_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:05:35.555123+00:00
-- url     : https://prove2.me/submissions/f7b9d962-fc87-467b-ba5b-cca6ae31f021

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz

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
    fderiv ℝ (fun Q : Pt E g => ψ Q.1) P w = fderiv ℝ ψ P.1 w.1 := by
  have : HasFDerivAt (fun Q : Pt E g => ψ Q.1) ((fderiv ℝ ψ P.1).comp (ContinuousLinearMap.fst ℝ E (Fin g → ℂ))) P :=
    hψ.hasFDerivAt.comp P (hasFDerivAt_fst)
  rw [this.fderiv]; rfl
end GlobalTheory.TorsionForm.Leibniz
