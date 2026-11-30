-- Prove2me | solution 1 for Scott1980.Neighborhood.exists_bitSelect_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:02.724696+00:00
-- url     : https://prove2.me/submissions/55d2b33b-7299-40e5-a6e2-09d2749912fd

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_fa.hex_76.Thm_Scott1980_Neighborhood_bitSelect_cons

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution {L sub : List ℕ} (hsub : sub.Sublist L) :
    ∃ b, b < 2 ^ L.length ∧ bitSelect L b = sub := by
  induction hsub with
  | slnil => exact ⟨0, by rw [List.length_nil, pow_zero]; exact Nat.one_pos, rfl⟩
  | @cons l₁ l₂ e _h ih =>
    obtain ⟨b, hb, heq⟩ := ih
    refine ⟨2 * b, ?_, ?_⟩
    · have hpow : 2 ^ (l₂.length + 1) = 2 ^ l₂.length * 2 := pow_succ 2 l₂.length
      rw [List.length_cons]; omega
    · rw [bitSelect_cons, if_neg (by omega), show 2 * b / 2 = b by omega]; exact heq
  | @cons_cons l₁ l₂ e _h ih =>
    obtain ⟨b, hb, heq⟩ := ih
    refine ⟨2 * b + 1, ?_, ?_⟩
    · have hpow : 2 ^ (l₂.length + 1) = 2 ^ l₂.length * 2 := pow_succ 2 l₂.length
      rw [List.length_cons]; omega
    · rw [bitSelect_cons, if_pos (by omega), show (2 * b + 1) / 2 = b by omega]; rw [heq]
end Scott1980.Neighborhood
