-- Prove2me | solution 1 for GlobalTheory.T.translation_preserves_flat_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:24:40.246187+00:00
-- url     : https://prove2.me/submissions/6604c703-911e-4ce9-9b50-947003453175

import Mathlib
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Theorems.hex_a9.hex_17.Thm_GlobalTheory_TranslFlat_transl_holomorphic_preserves_flat_form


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ x : Fl g, DifferentiableOn ℂ (transl τ x) (cov B g) ∧ ∀ P ∈ cov B g, pull (transl τ x) (om0 τ) P = om0 τ P := by
  first | exact @GlobalTheory.TranslFlat.transl_holomorphic_preserves_flat_form | exact GlobalTheory.TranslFlat.transl_holomorphic_preserves_flat_form | (intros; apply GlobalTheory.TranslFlat.transl_holomorphic_preserves_flat_form <;> assumption)
end _root_.GlobalTheory.T
