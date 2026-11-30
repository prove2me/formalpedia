-- Prove2me | solution 1 for Erdos274.smul_set_inter_smul_set_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:49.74577+00:00
-- url     : https://prove2.me/submissions/e51eb0fb-4189-4382-8090-39e1c33907bb

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Theorems.hex_01.hex_cc.Thm_Erdos274_smul_set_eq_of_mem

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]
namespace Erdos274
theorem _root_.solution {H K : Subgroup G} {g k x : G}
    (hx : x ∈ g • (H : Set G) ∩ k • (K : Set G)) :
    g • (H : Set G) ∩ k • (K : Set G) = x • ((H ⊓ K : Subgroup G) : Set G) := by
  obtain ⟨hxH, hxK⟩ := hx
  rw [smul_set_eq_of_mem hxH, smul_set_eq_of_mem hxK, ← Set.smul_set_inter,
    ← Subgroup.coe_inf]
end Erdos274
