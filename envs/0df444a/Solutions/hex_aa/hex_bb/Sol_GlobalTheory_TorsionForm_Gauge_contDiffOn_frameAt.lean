-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.contDiffOn_frameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:16.453573+00:00
-- url     : https://prove2.me/submissions/6ef41270-7265-4b3b-be2b-c5423d75f3a7

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt
import Theorems.hex_51.hex_d9.Thm_GlobalTheory_TorsionForm_FrameSmooth_entSmooth_inv
import Theorems.hex_dc.hex_6f.Thm_GlobalTheory_TorsionForm_FrameSmooth_entSmooth_conjTranspose
import Theorems.hex_2b.hex_1f.Thm_GlobalTheory_TorsionForm_FrameSmooth_entSmooth_fibMat
import Theorems.hex_42.hex_23.Thm_GlobalTheory_TorsionForm_FrameSmooth_contDiffOn_extMap
import Theorems.hex_a6.hex_e4.Thm_GlobalTheory_TorsionForm_FrameSmooth_entSmooth_of_isPeriodMap
import Theorems.hex_78.hex_57.Thm_GlobalTheory_TorsionForm_FrameSmooth_entSmooth_den
import Theorems.hex_6a.hex_25.Thm_GlobalTheory_SiegelAction_den_isUnit_of_isPeriodMap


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
open Matrix Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open GlobalTheory.TorsionForm.FrameSmooth
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : ℕ} (n : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g),
    IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) →
    ContDiffOn ℝ ∞ (fun b => frameAt n τ γ b) B := by
  intro E _ _ _ g n B τ γ hτ hγ
  exact contDiffOn_extMap (entSmooth_fibMat n (entSmooth_conjTranspose (entSmooth_inv
    (entSmooth_den (entSmooth_of_isPeriodMap hτ) γ)
    (GlobalTheory.SiegelAction.den_isUnit_of_isPeriodMap B τ γ hγ))))
end GlobalTheory.TorsionForm.Gauge
