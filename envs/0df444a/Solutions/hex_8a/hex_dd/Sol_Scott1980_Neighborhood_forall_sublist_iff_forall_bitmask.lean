-- Prove2me | solution 1 for Scott1980.Neighborhood.forall_sublist_iff_forall_bitmask
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:55:54.784398+00:00
-- url     : https://prove2.me/submissions/e01d73fd-c842-4f97-adc6-fb34728a8729

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_9b.hex_a2.Thm_Scott1980_Neighborhood_bitSelect_sublist
import Theorems.hex_92.hex_84.Thm_Scott1980_Neighborhood_exists_bitSelect_lt
import Theorems.hex_dd.hex_30.Thm_Domain_Recursive_decodeList_length_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution (c : ℕ) (p : List ℕ → Prop) :
    (∀ sub, sub.Sublist (decodeList c) → p sub) ↔
      ∀ b, b < 2 ^ c → p (bitSelect (decodeList c) b) := by
  constructor
  · intro hall b _; exact hall _ (bitSelect_sublist _ _)
  · intro hall sub hsub
    obtain ⟨b, hb, heq⟩ := exists_bitSelect_lt hsub
    have hb' : b < 2 ^ c :=
      Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (Nat.le_succ 1) (decodeList_length_le c))
    rw [← heq]; exact hall b hb'
end Scott1980.Neighborhood
