-- Prove2me | solution 1 for GlobalTheory.TranslFlat.per_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:30:57.809+00:00
-- url     : https://prove2.me/submissions/0785d1d9-3f47-43a0-929d-ed82803bedec

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm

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
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) : per τ (-x) = - per τ x := by
  ext i; simp [per, Matrix.vecMul, dotProduct, Finset.sum_neg_distrib]; ring
end GlobalTheory.TranslFlat
