-- Prove2me | solution 1 for TuranStability.exists_embedding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:09:10.686435+00:00
-- url     : https://prove2.me/submissions/01e10167-2d50-48b9-96a8-f902051d0a05

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_a8.hex_39.Thm_TuranStability_Embedding_exists_embedding


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace TuranStability
theorem _root_.solution {β : Type*} [Fintype β] (L : SimpleGraph β) {r : ℕ}
    (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y) (s : Fin r → Finset α) {η d : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hηd : 2 * card β * η ≤ d ^ card β) (hsize : ∀ i, 2 * card β ≤ d ^ card β * #(s i))
    (hs : ∀ i j, i ≠ j → ∀ A ⊆ s i, ∀ B ⊆ s j, η * #(s i) ≤ #A → η * #(s j) ≤ #B →
      d ≤ G.edgeDensity A B) :
    ∃ f : β → α, Function.Injective f ∧ (∀ x, f x ∈ s (c x)) ∧
      ∀ x y, L.Adj x y → G.Adj (f x) (f y) :=
  _root_.Embedding.exists_embedding G L c hc s hη hη₁ hd hd₁ hηd hsize hs
end TuranStability
