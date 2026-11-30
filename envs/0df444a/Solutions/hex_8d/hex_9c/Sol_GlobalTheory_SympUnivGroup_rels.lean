-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.rels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:04.615565+00:00
-- url     : https://prove2.me/submissions/7c1818ce-e08f-4c8b-bf14-bc14e01efbc3

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
import Theorems.hex_79.hex_57.Thm_GlobalTheory_SympUnivGroup_cx_mul
import Theorems.hex_34.hex_5b.Thm_GlobalTheory_SympUnivGroup_cx_sub
import Theorems.hex_48.hex_5a.Thm_GlobalTheory_SympUnivGroup_cx_one
import Theorems.hex_db.hex_2f.Thm_GlobalTheory_SympUnivGroup_cx_transpose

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
theorem _root_.solution (γ : Sp g) :
    (cx γ.mat.toBlocks₁₁)ᵀ * cx γ.mat.toBlocks₂₁ = (cx γ.mat.toBlocks₂₁)ᵀ * cx γ.mat.toBlocks₁₁ ∧
    (cx γ.mat.toBlocks₁₂)ᵀ * cx γ.mat.toBlocks₂₂ = (cx γ.mat.toBlocks₂₂)ᵀ * cx γ.mat.toBlocks₁₂ ∧
    (cx γ.mat.toBlocks₁₁)ᵀ * cx γ.mat.toBlocks₂₂ - (cx γ.mat.toBlocks₂₁)ᵀ * cx γ.mat.toBlocks₁₂ = 1 := by
  have h : γ.mat ∈ symplecticGroup (Fin g) ℝ := γ.2
  rw [← fromBlocks_toBlocks γ.mat] at h
  obtain ⟨h1, h2, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← cx_transpose, ← cx_transpose, ← cx_mul, ← cx_mul, h1]
  · rw [← cx_transpose, ← cx_transpose, ← cx_mul, ← cx_mul, h2]
  · rw [← cx_transpose, ← cx_transpose, ← cx_mul, ← cx_mul, ← cx_sub, h3, cx_one]
end GlobalTheory.SympUnivGroup
