-- Prove2me | solution 1 for Erdos274.exists_maximal_normal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:40.135166+00:00
-- url     : https://prove2.me/submissions/17ac1333-0fd9-4ad1-9ab6-3ce0c381e25e

module
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Data.Fintype.Powerset
public import Definitions.hex_da.hex_a8.Def_Erdos274_FiniteGroup_MaximalNormal

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
universe u
namespace Erdos274
theorem _root_.solution (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    ∃ L : Subgroup G, L.Normal ∧ L ≠ ⊤ ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → L ≤ N → N = L := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  set S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊤} with hS_def
  have hfin : S.Finite := Set.toFinite S
  have hne : S.Nonempty := ⟨⊥, Subgroup.normal_bot, bot_ne_top⟩
  obtain ⟨L, hLmem, hLmax⟩ := hfin.exists_maximal hne
  exact ⟨L, hLmem.1, hLmem.2,
    fun N hN hNtop hLN ↦ le_antisymm (hLmax ⟨hN, hNtop⟩ hLN) hLN⟩
end Erdos274
