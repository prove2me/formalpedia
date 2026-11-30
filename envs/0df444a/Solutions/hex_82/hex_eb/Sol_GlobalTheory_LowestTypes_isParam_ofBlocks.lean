-- Prove2me | solution 1 for GlobalTheory.LowestTypes.isParam_ofBlocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:15:02.270331+00:00
-- url     : https://prove2.me/submissions/155549f1-1a42-4a8c-8616-769cd75ef28b

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Theorems.hex_32.hex_85.Thm_GlobalTheory_LowestTypes_getD_mem
import Theorems.hex_43.hex_45.Thm_GlobalTheory_LowestTypes_getD_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes
namespace GlobalTheory.LowestTypes
theorem _root_.solution {p q : ℕ} {l₁ l₂ : List ℚ} (h₁ : l₁.length = p) (h₂ : l₂.length = q)
    (s₁ : l₁.Pairwise (· > ·)) (s₂ : l₂.Pairwise (· > ·)) (nd : (l₁ ++ l₂).Nodup) (t : ℕ)
    (hc : ∀ e ∈ l₁ ++ l₂, ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k) :
    IsParam (ofBlocks l₁ l₂ : Ix p q → ℚ) := by
  obtain ⟨-, -, n3⟩ := List.nodup_append.1 nd
  have hm : ∀ a : Ix p q, ∃ k : ℤ, ofBlocks l₁ l₂ a = ((t : ℚ) + 1) / 2 + k := by
    rintro (i | i)
    · exact hc _ (List.mem_append_left _ (getD_mem h₁ i))
    · exact hc _ (List.mem_append_right _ (getD_mem h₂ i))
  refine ⟨?_, ?_, fun a => ?_, fun a b => ?_⟩
  · rintro (i | i) (j | j) hij
    · rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (getD_lt h₁ s₁ h).ne'
      · rw [h]
      · exact absurd hij (getD_lt h₁ s₁ h).ne
    · exact absurd hij (n3 _ (getD_mem h₁ i) _ (getD_mem h₂ j))
    · exact absurd hij.symm (n3 _ (getD_mem h₁ j) _ (getD_mem h₂ i))
    · rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (getD_lt h₂ s₂ h).ne'
      · rw [h]
      · exact absurd hij (getD_lt h₂ s₂ h).ne
  · rintro (i | i) (j | j) hij
    · exact getD_lt h₁ s₁ hij
    · exact hij.elim
    · exact hij.elim
    · exact getD_lt h₂ s₂ hij
  · obtain ⟨k, hk⟩ := hm a
    exact ⟨t + 1 + 2 * k, by rw [hk]; push_cast; ring⟩
  · obtain ⟨k, hk⟩ := hm a
    obtain ⟨m, hm⟩ := hm b
    exact ⟨k - m, by rw [hk, hm]; push_cast; ring⟩
end GlobalTheory.LowestTypes
