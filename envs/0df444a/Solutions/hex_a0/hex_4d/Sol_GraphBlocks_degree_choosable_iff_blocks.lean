-- Prove2me | solution 1 for GraphBlocks.degree_choosable_iff_blocks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:25:31.652063+00:00
-- url     : https://prove2.me/submissions/1f3357be-44ff-4549-8185-34b595936a7e

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_d0.hex_68.Thm_GraphBlocks_witness_iff
public import Theorems.hex_9a.hex_f7.Thm_ErdosRubinTaylor_degree_choosable_iff


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Fintype V] [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) →
        ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v) ↔
      ∃ B : Set V, IsBlock G B ∧ ¬ (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce B ≃g cycleGraph n) := by
  exact (ErdosRubinTaylor.degree_choosable_iff G hconn).trans (witness_iff G)
end GraphBlocks
