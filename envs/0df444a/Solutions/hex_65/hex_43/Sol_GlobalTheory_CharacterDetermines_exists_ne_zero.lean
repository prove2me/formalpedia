-- Prove2me | solution 1 for GlobalTheory.CharacterDetermines.exists_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:51:13.58641+00:00
-- url     : https://prove2.me/submissions/6a856120-6154-40ce-9d78-4f3d4edbd489

import Mathlib
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfCharacterEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CharacterDetermines
open Representation Module
variable {G V W V' W' : Type} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.CharacterDetermines
theorem _root_.solution [Finite G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Nontrivial V]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (h : ρ.character = σ.character) :
    ∃ f : IntertwiningMap ρ σ, f ≠ 0 := by
  have := Fintype.ofFinite G
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have h1 := card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  have h2 := card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [← h, h2] at h1
  have hid : IntertwiningMap.id ρ ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    intro h0
    exact hv (by simpa using DFunLike.congr_fun h0 v)
  have hpos : 0 < finrank ℂ (IntertwiningMap ρ ρ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hid⟩
  have heq : finrank ℂ (IntertwiningMap ρ ρ) = finrank ℂ (IntertwiningMap ρ σ) := by
    exact_mod_cast h1
  rw [heq] at hpos
  exact Module.finrank_pos_iff_exists_ne_zero.mp hpos
end GlobalTheory.CharacterDetermines
