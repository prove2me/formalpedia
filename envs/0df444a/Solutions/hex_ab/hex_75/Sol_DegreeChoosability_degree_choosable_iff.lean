-- Prove2me | solution 1 for DegreeChoosability.degree_choosable_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:20:11.233417+00:00
-- url     : https://prove2.me/submissions/7e51f185-29fe-46d9-9aa6-b36e3ee60f44

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_9a.hex_f7.Thm_ErdosRubinTaylor_degree_choosable_iff


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open DegreeChoosability
open GraphBlocks
variable {V : Type*} [Fintype V]
namespace DegreeChoosability
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) →
        ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v) ↔
      ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n) :=
  ErdosRubinTaylor.degree_choosable_iff G hconn
end DegreeChoosability
