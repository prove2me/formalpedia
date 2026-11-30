-- Prove2me | solution 1 for GlobalTheory.ReframeVert.differentiableAt_den_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:35:34.097904+00:00
-- url     : https://prove2.me/submissions/2a00e4cb-a530-4e4c-9c5f-04cbdf47ad09

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReframeVert
namespace GlobalTheory.ReframeVert
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
    (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (hτ : IsPeriodMap B τ) {b : E}
    (hb : b ∈ B) (i j : Fin g) : DifferentiableAt ℂ (fun y => den γ (τ y) i j) b := by
  have h : ∀ k l, DifferentiableAt ℂ (fun y => τ y k l) b := fun k l =>
    (hτ.2.1 k l).differentiableAt (hτ.1.mem_nhds hb)
  simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
  fun_prop
end GlobalTheory.ReframeVert
