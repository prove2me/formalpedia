-- Prove2me | solution 1 for GlobalTheory.T.flat_form_fibre_integral_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:51:46.700649+00:00
-- url     : https://prove2.me/submissions/2be9f76a-764c-4f7f-bf80-fe0ab5fbb2d1

import Mathlib
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_8b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOneStatement
import Theorems.hex_f4.hex_f2.Thm_GlobalTheory_FibreInt_fibreIntegral_flatForm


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ b ∈ B, fibreInt τ (om0 τ) b = 1 := by
  first | exact @GlobalTheory.FibreInt.fibreIntegral_flatForm | exact GlobalTheory.FibreInt.fibreIntegral_flatForm | (intros; apply GlobalTheory.FibreInt.fibreIntegral_flatForm <;> assumption)
end _root_.GlobalTheory.T
