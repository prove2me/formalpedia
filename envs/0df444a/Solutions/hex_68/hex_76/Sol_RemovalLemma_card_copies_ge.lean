-- Prove2me | solution 1 for RemovalLemma.card_copies_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:48:07.136055+00:00
-- url     : https://prove2.me/submissions/51e49763-db1c-423f-9ea4-61eb4022f4a9

module
public import Mathlib
public import Definitions.hex_36.hex_a7.Def_RemovalLib_GraphRemoval
public import Definitions.hex_e1.hex_c0.Def_GraphRemovalLemma_Solution
public import Theorems.hex_af.hex_84.Thm_GraphRemoval_card_copies_ge


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open RemovalLemma
namespace RemovalLemma
theorem _root_.solution {α β : Type*} [Fintype β] (L : SimpleGraph β)
    (G : SimpleGraph α) [DecidableRel G.Adj] (s : β → Finset α) {η d : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1) (hd : 0 < d) (hd₁ : d ≤ 1) (hηd : 2 * card β * η ≤ d ^ card β)
    (hsize : ∀ x, 4 * card β ≤ d ^ card β * #(s x))
    (hs : ∀ x y, L.Adj x y → ∀ A ⊆ s x, ∀ B ⊆ s y, η * #(s x) ≤ #A → η * #(s y) ≤ #B →
      d ≤ G.edgeDensity A B) :
    (d ^ card β / 4) ^ card β * ∏ x, (#(s x) : ℝ) ≤
      Nat.card {f : β ↪ α // (∀ x, f x ∈ s x) ∧ ∀ x y, L.Adj x y → G.Adj (f x) (f y)} :=
  GraphRemoval.card_copies_ge L G s hη hη₁ hd hd₁ hηd hsize hs
end RemovalLemma
