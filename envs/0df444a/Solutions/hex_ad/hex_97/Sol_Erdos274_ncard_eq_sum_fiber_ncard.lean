-- Prove2me | solution 1 for Erdos274.ncard_eq_sum_fiber_ncard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:00.431983+00:00
-- url     : https://prove2.me/submissions/096b7dec-8dce-44b2-a14d-b0ea916ea38c

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Theorems.hex_92.hex_79.Thm_Erdos274_ncard_eq_sum_set_fibers


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
namespace Erdos274
theorem _root_.solution (S : Set G) (K : Subgroup G) [Fintype (G ⧸ K)] :
    S.ncard = ∑ c : G ⧸ K, (S ∩ QuotientGroup.mk ⁻¹' {c}).ncard := by
  simpa [Set.preimage] using
    (ncard_eq_sum_set_fibers S (QuotientGroup.mk : G → G ⧸ K))
end Erdos274
