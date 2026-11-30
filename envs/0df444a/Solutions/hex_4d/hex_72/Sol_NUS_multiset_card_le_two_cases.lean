-- Prove2me | solution 1 for NUS.multiset_card_le_two_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:21:55.665764+00:00
-- url     : https://prove2.me/submissions/42ac3fc0-ba76-45ab-9d7c-205517dbe826

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} (ν : Multiset V) (hν : ν.card ≤ 2) :
    ν = 0 ∨ (∃ a, ν = {a}) ∨ ∃ a b, ν = {a, b} := by
  rcases Nat.eq_zero_or_pos ν.card with h0 | hp
  · exact Or.inl (Multiset.card_eq_zero.mp h0)
  have hc : ν.card = 1 ∨ ν.card = 2 := by omega
  rcases hc with h1 | h2
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
    exact Or.inr (Or.inl ⟨a, ha⟩)
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h2
    exact Or.inr (Or.inr ⟨a, b, hab⟩)
end NUS
