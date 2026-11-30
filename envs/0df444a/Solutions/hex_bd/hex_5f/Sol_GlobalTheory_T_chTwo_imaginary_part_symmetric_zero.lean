-- Prove2me | solution 1 for GlobalTheory.T.chTwo_imaginary_part_symmetric_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:47.555245+00:00
-- url     : https://prove2.me/submissions/cdc55297-ae35-43e6-ac00-6d5fd27d7f1b

import Mathlib
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZero
import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZeroStatement
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_ImSymmChTwo_chTwo_im_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {g : ℕ} {Z : E → Matrix (Fin g) (Fin g) ℂ} {W : Set E} {w : E}, IsOpen W → w ∈ W → (∀ i k, DifferentiableOn ℂ (fun x => Z x i k) W) → (∀ x ∈ W, (Z x).IsSymm) → IsUnit ((Z w).map fun c => ((c.im : ℝ) : ℂ)).det → ∀ ξ₁ η₁ ξ₂ η₂ : E, chTwo (fun x => (Z x).map fun c => ((c.im : ℝ) : ℂ)) w ξ₁ η₁ ξ₂ η₂ = 0 := by
  first | exact @GlobalTheory.ImSymmChTwo.chTwo_im_eq_zero | exact GlobalTheory.ImSymmChTwo.chTwo_im_eq_zero | (intros; apply GlobalTheory.ImSymmChTwo.chTwo_im_eq_zero <;> assumption)
end _root_.GlobalTheory.T
