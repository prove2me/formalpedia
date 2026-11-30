-- Prove2me | solution 2 for FactorialHypergraph.piCard_le_add_primesIn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:43:02.034544+00:00
-- url     : https://prove2.me/submissions/36178c05-cb29-461a-8c6b-dc862b3ad196

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (L B : ℕ) : piCard B ≤ (L + 1) + (primesIn L B).card := by
  unfold piCard primesIn
  calc ((Finset.range (B + 1)).filter Nat.Prime).card
      ≤ (Finset.range (L + 1) ∪ (Finset.Ioc L B).filter Nat.Prime).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
        by_cases h : x < L + 1
        · exact Or.inl h
        · exact Or.inr ⟨⟨by omega, by omega⟩, hx.2⟩
    _ ≤ (Finset.range (L + 1)).card + ((Finset.Ioc L B).filter Nat.Prime).card := Finset.card_union_le _ _
    _ = (L + 1) + ((Finset.Ioc L B).filter Nat.Prime).card := by rw [Finset.card_range]

