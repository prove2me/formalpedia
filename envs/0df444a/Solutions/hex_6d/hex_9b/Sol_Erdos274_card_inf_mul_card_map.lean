-- Prove2me | solution 1 for Erdos274.card_inf_mul_card_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:56.935497+00:00
-- url     : https://prove2.me/submissions/79e7f20f-6f87-4b17-b904-abcc21a138f2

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
theorem _root_.solution (H K : Subgroup G) [K.Normal] :
    Nat.card (H ⊓ K : Subgroup G) * Nat.card (H.map (QuotientGroup.mk' K)) =
      Nat.card H := by
  set f := (QuotientGroup.mk' K).comp H.subtype with hf
  have hker : f.ker = (H ⊓ K).subgroupOf H := by
    rw [hf, ← MonoidHom.comap_ker, QuotientGroup.ker_mk',
      Subgroup.inf_subgroupOf_left K H]
    rfl
  have hrange : f.range = H.map (QuotientGroup.mk' K) := by
    rw [hf, MonoidHom.range_comp, Subgroup.range_subtype]
  have h1 : Nat.card H =
      Nat.card (↥H ⧸ f.ker) * Nat.card f.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hrange,
    hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv]
    at h1
  rw [mul_comm]
  exact h1.symm
end Erdos274
