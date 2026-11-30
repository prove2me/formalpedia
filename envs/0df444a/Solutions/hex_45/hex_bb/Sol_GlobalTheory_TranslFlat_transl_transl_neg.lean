-- Prove2me | solution 1 for GlobalTheory.TranslFlat.transl_transl_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:50:39.001927+00:00
-- url     : https://prove2.me/submissions/bb06f4b8-1f21-40e3-b85c-e3096dbfd83b

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Theorems.hex_a3.hex_56.Thm_GlobalTheory_TranslFlat_per_neg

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
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (x : Fl g) (P : Pt E g) :
    transl τ x (transl τ (-x) P) = P := by
  simp [transl, per_neg]
end GlobalTheory.TranslFlat
