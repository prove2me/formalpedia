-- Prove2me | solution 1 for Erdos274.ncard_eq_card_mul_ncard_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:10.236541+00:00
-- url     : https://prove2.me/submissions/da55565a-c755-4052-b3ae-59859d718a29

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]
namespace Erdos274
theorem _root_.solution {P : Subgroup G} {S : Set G}
    (hsat : ∀ x ∈ S, ∀ y : G,
      (QuotientGroup.mk y : G ⧸ P) = QuotientGroup.mk x → y ∈ S) :
    S.ncard = Nat.card P * (QuotientGroup.mk '' S : Set (G ⧸ P)).ncard := by
  have hS : QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' S : Set (G ⧸ P)) = S :=
    (Set.subset_preimage_image _ S).antisymm' fun y ⟨x, hxS, hxy⟩ ↦ hsat x hxS y hxy.symm
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← QuotientGroup.card_preimage_mk, hS]
end Erdos274
