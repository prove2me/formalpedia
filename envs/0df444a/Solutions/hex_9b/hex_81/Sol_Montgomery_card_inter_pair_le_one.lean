-- Prove2me | solution 1 for Montgomery.card_inter_pair_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:29:10.512821+00:00
-- url     : https://prove2.me/submissions/453da5d1-c075-41dc-b907-e41d4f0e2263

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {K : Finset V}
    (hK : ∀ x ∈ K, ∀ y ∈ K, part x = part y → x = y) {a b : V} (hab : part a = part b) :
    #(K ∩ {a, b}) ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_inter, mem_insert, mem_singleton] at hx hy
  apply hK x hx.1 y hy.1
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]
end Montgomery
