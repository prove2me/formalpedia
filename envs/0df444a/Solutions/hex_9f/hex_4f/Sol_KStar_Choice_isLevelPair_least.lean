-- Prove2me | solution 1 for KStar.Choice.isLevelPair_least
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:26.998077+00:00
-- url     : https://prove2.me/submissions/45a8d82f-3617-4c58-a85b-881f77154da6

import Mathlib
import Definitions.hex_f6.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LevelEqThreeFiveIff
import Theorems.hex_7a.hex_58.Thm_KStar_Choice_exists_isLevelPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Choice
namespace KStar.Choice
theorem _root_.solution {N : ℕ} (hN : N ≠ 0) :
    IsLevelPair N (levelFst N) (levelSnd N) ∧ levelSnd' N = levelSnd N ∧
      levelSnd N < 4 * max N 2 ∧
      ∀ a b, IsLevelPair N a b → levelFst N ≤ a ∧ levelSnd N ≤ b := by
  obtain ⟨a₀, b₀, h₀, hb₀⟩ := exists_isLevelPair hN
  have hfst : ∀ a b, IsLevelPair N a b → levelFst N ≤ a := fun a b h =>
    Nat.sInf_le (s := {a | ∃ b, IsLevelPair N a b}) ⟨b, h⟩
  have hsnd : ∀ a b, IsLevelPair N a b → levelSnd N ≤ b := fun a b h =>
    Nat.sInf_le (s := {b | ∃ a, IsLevelPair N a b}) ⟨a, h⟩
  obtain ⟨b₁, h₁⟩ : ∃ b, IsLevelPair N (levelFst N) b :=
    Nat.sInf_mem (s := {a | ∃ b, IsLevelPair N a b}) ⟨a₀, b₀, h₀⟩
  obtain ⟨a₂, h₂⟩ : ∃ a, IsLevelPair N a (levelSnd N) :=
    Nat.sInf_mem (s := {b | ∃ a, IsLevelPair N a b}) ⟨b₀, a₀, h₀⟩
  have hp : IsLevelPair N (levelFst N) (levelSnd N) := by
    have e1 := hfst _ _ h₂
    have e2 := hsnd _ _ h₁
    have e3 := h₂.lt
    have e4 := h₁.lt_two_mul
    exact ⟨h₁.prime_fst, h₂.prime_snd, h₁.ne_two, by omega, by omega, h₁.not_dvd_fst,
      h₂.not_dvd_snd⟩
  refine ⟨hp, le_antisymm ?_ ?_, lt_of_le_of_lt (hsnd _ _ h₀) hb₀,
    fun a b h => ⟨hfst a b h, hsnd a b h⟩⟩
  · exact Nat.sInf_le (s := {b | IsLevelPair N (levelFst N) b}) hp
  · have h' : IsLevelPair N (levelFst N) (levelSnd' N) :=
      Nat.sInf_mem (s := {b | IsLevelPair N (levelFst N) b}) ⟨_, hp⟩
    exact hsnd _ _ h'
end KStar.Choice
