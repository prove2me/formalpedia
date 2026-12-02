-- Prove2me | solution 1 for TuranStability.card_transversalCliques_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:08:34.307073+00:00
-- url     : https://prove2.me/submissions/a4b95e98-4f2a-460f-8828-583ba7488891

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_2c.hex_00.Thm_TuranStability_CliqueCounting_card_transversalCliques_ge


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace TuranStability
theorem _root_.solution {r : ℕ} (s : Fin r → Finset α) {η d : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1) (hd : 0 < d) (hηd : 2 * r * η ≤ d ^ (r - 1))
    (hs : ∀ i j, i ≠ j → ∀ A ⊆ s i, ∀ B ⊆ s j, η * #(s i) ≤ #A → η * #(s j) ≤ #B →
      d ≤ G.edgeDensity A B) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)} :=
  _root_.CliqueCounting.card_transversalCliques_ge G s hη hη₁ hd hηd hs
end TuranStability
