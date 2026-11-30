-- Prove2me | solution 1 for GlobalTheory.SympBase.rc_mul_fromRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:03:23.270636+00:00
-- url     : https://prove2.me/submissions/2b333dad-9638-4fef-a09d-2283a7ccd5a7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform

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
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}
namespace GlobalTheory.SympBase
theorem _root_.solution (γ : Sp g) (τ : Matrix (Fin g) (Fin g) ℂ) :
    rc γ.mat * fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) = fromRows (numer γ τ) (den γ τ) := by
  have h : rc γ.mat = fromBlocks (rc γ.mat.toBlocks₁₁) (rc γ.mat.toBlocks₁₂)
      (rc γ.mat.toBlocks₂₁) (rc γ.mat.toBlocks₂₂) := by
    ext (i | i) (j | j) <;> rfl
  rw [h, fromBlocks_mul_fromRows]
  simp [numer, den]
end GlobalTheory.SympBase
