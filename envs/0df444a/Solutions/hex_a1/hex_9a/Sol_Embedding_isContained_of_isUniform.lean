-- Prove2me | solution 1 for Embedding.isContained_of_isUniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:50:10.238218+00:00
-- url     : https://prove2.me/submissions/764f26d0-7b23-4da2-b4b0-0820d855f64a

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
public import Theorems.hex_96.hex_15.Thm_Embedding_exists_embedding_of_isUniform

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Embedding
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace Embedding
theorem _root_.solution {β : Type*} [Fintype β]
    (L : SimpleGraph β) {r : ℕ} (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y)
    (s : Fin r → Finset α) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hεd : 2 * card β * ε ≤ d ^ card β) (hsize : ∀ i, 2 * card β ≤ d ^ card β * #(s i))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    L.IsContained G := by
  obtain ⟨f, hinj, -, hadj⟩ :=
    exists_embedding_of_isUniform G L c hc s hε hd hd₁ hεd hsize hu hdens
  exact ⟨Hom.toCopy (⟨f, fun h => hadj _ _ h⟩ : L →g G) hinj⟩
end Embedding
