-- Prove2me | solution 1 for Embedding.exists_embedding_of_isUniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:38:40.667072+00:00
-- url     : https://prove2.me/submissions/636e6ef4-1aaa-4255-b1d1-295458d06fd9

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
public import Theorems.hex_29.hex_e4.Thm_Embedding_exists_embedding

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
    ∃ f : β → α, Function.Injective f ∧ (∀ x, f x ∈ s (c x)) ∧
      ∀ x y, L.Adj x y → G.Adj (f x) (f y) := by
  refine exists_embedding G L c hc s (η := min ε 1) (lt_min hε one_pos) (min_le_right _ _) hd hd₁
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hεd) hsize ?_
  intro i j hij A hA B hB hA' hB'
  have h1 := hdens i j hij
  have h2 : (G.edgeDensity (s i) (s j) : ℝ) ≤ 1 := by exact_mod_cast edgeDensity_le_one _ _ _
  rw [min_eq_left (by linarith)] at hA' hB'
  have := hu i j hij hA hB (by rw [mul_comm]; exact hA') (by rw [mul_comm]; exact hB')
  rw [abs_sub_lt_iff] at this
  linarith
end Embedding
