-- Prove2me | solution 1 for GlobalTheory.TranslFlat.transl_holomorphic_preserves_flat_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:14:36.270462+00:00
-- url     : https://prove2.me/submissions/d96dd4f9-6060-49c7-95a2-a72918e7490c

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Theorems.hex_9d.hex_ce.Thm_GlobalTheory_TranslFlat_translInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TranslFlat
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.TranslFlat
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ →
    ∀ x : Fl g, DifferentiableOn ℂ (transl τ x) (cov B g) ∧
      ∀ P ∈ cov B g, pull (transl τ x) (om0 τ) P = om0 τ P :=
  fun hτ => translInv hτ
end GlobalTheory.TranslFlat
