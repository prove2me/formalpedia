-- Prove2me | solution 1 for TuranStability.card_transversalCliques_ge_of_isUniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:08:35.218389+00:00
-- url     : https://prove2.me/submissions/38ea307e-7368-44a6-9ccc-0a1e37a835e0

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_61.hex_3e.Thm_TuranStability_CliqueCounting_card_transversalCliques_ge_of_isUniform


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace TuranStability
theorem _root_.solution {r : ℕ} (s : Fin r → Finset α) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hεd : 2 * r * ε ≤ d ^ (r - 1))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)} :=
  _root_.CliqueCounting.card_transversalCliques_ge_of_isUniform G s hε hd hεd hu hdens
end TuranStability
