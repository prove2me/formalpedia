-- Prove2me | solution 1 for FactorialHypergraph.piCard_le_add_primesIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:42.251161+00:00
-- url     : https://prove2.me/submissions/45624958-ace6-47fe-8259-00a75f84707e

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Theorems.hex_ef.hex_70.Thm_FactorialHypergraph_mem_primesIn


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (L B : ℕ) : piCard B ≤ (L + 1) + (primesIn L B).card := by
  classical
  have hsub : (Finset.range (B + 1)).filter Nat.Prime
      ⊆ Finset.range (L + 1) ∪ primesIn L B := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rcases Nat.lt_or_ge L p with hlt | hle
    · exact Finset.mem_union_right _ (mem_primesIn.mpr ⟨⟨hlt, by omega⟩, hp.2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  calc piCard B ≤ (Finset.range (L + 1) ∪ primesIn L B).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (L + 1)).card + (primesIn L B).card := Finset.card_union_le _ _
    _ = (L + 1) + (primesIn L B).card := by rw [Finset.card_range]
end FactorialHypergraph
