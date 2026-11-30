-- Prove2me | solution 1 for GlobalTheory.SympBase.hecke_relation_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:12:21.157264+00:00
-- url     : https://prove2.me/submissions/bbd2ca8c-0517-41ab-92e7-e2b5f591d07a

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Theorems.hex_80.hex_53.Thm_GlobalTheory_SympBase_rc_mul_fromRows
import Theorems.hex_0f.hex_12.Thm_GlobalTheory_SympBase_rc_symplectic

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
    (den γ τ)ᵀ * numer γ τ - (numer γ τ)ᵀ * den γ τ = τ - τᵀ := by
  rw [← GlobalTheory.IndefiniteRowSideFullHecke.PluriharmonicHolomorphic.fromRows_transpose_J_mul_fromRows, ← rc_mul_fromRows, transpose_mul]
  have := GlobalTheory.IndefiniteRowSideFullHecke.PluriharmonicHolomorphic.fromRows_transpose_J_mul_fromRows τ 1
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at this
  rw [← this]
  conv_rhs => rw [← rc_symplectic γ]
  simp only [Matrix.mul_assoc]
end GlobalTheory.SympBase
