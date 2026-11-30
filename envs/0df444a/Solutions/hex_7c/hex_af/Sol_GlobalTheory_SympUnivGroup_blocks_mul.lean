-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.blocks_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:19.267735+00:00
-- url     : https://prove2.me/submissions/c4ca550a-075a-42b9-a73f-5bcb9b46033c

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction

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
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution (γ γ' : Sp g) :
    (γ * γ').mat.toBlocks₁₁ = γ.mat.toBlocks₁₁ * γ'.mat.toBlocks₁₁ + γ.mat.toBlocks₁₂ * γ'.mat.toBlocks₂₁ ∧
    (γ * γ').mat.toBlocks₁₂ = γ.mat.toBlocks₁₁ * γ'.mat.toBlocks₁₂ + γ.mat.toBlocks₁₂ * γ'.mat.toBlocks₂₂ ∧
    (γ * γ').mat.toBlocks₂₁ = γ.mat.toBlocks₂₁ * γ'.mat.toBlocks₁₁ + γ.mat.toBlocks₂₂ * γ'.mat.toBlocks₂₁ ∧
    (γ * γ').mat.toBlocks₂₂ = γ.mat.toBlocks₂₁ * γ'.mat.toBlocks₁₂ + γ.mat.toBlocks₂₂ * γ'.mat.toBlocks₂₂ := by
  have h : (γ * γ').mat = γ.mat * γ'.mat := rfl
  rw [← fromBlocks_toBlocks γ.mat, ← fromBlocks_toBlocks γ'.mat, fromBlocks_multiply] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp
end GlobalTheory.SympUnivGroup
