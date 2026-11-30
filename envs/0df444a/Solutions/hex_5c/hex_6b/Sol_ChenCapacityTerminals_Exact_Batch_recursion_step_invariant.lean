-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.recursion_step_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:37:14.810128+00:00
-- url     : https://prove2.me/submissions/2a304814-7d38-4360-a908-17d6124e0d10

import Theorems.hex_89.hex_50.Thm_ChenCapacityTerminals_Exact_Batch_one_group_claims_network
import Theorems.hex_6c.hex_c4.Thm_ChenCapacityTerminals_Exact_region_value_transfer

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (q : ℕ) (J B : Finset ℕ) (U : ℝ) (hU : 0 ≤ U)
    (hBV : B ⊆ G.vertices \ {q})
    -- B minimizes f(X) - U |J ∩ X| over all sets of nonroots
    (hB : ∀ X ⊆ G.vertices \ {q}, cut G B - U * (J ∩ B).card ≤ cut G X - U * (J ∩ X).card)
    (t : ℕ) (htJ : t ∈ J) (htB : t ∈ B) (X : Finset ℕ) (hX : OptimalPair G q t X) :
    -- the restriction to B (arcs with heads in B, external tails redirected to q)
    let R : Network := ⟨insert q B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else q, e.head, e.capacity⟩)⟩
    -- t has an original minimum side inside B ...
    OptimalPair G q t (X ∩ B) ∧ X ∩ B ⊆ B ∧ cut G (X ∩ B) = cut G X ∧
    -- ... which stays a minimum side in the restriction, and every minimum side found in the
    -- restriction is an original minimum side of the same value
    OptimalPair R q t (X ∩ B) ∧
    ∀ Y, OptimalPair R q t Y → OptimalPair G q t Y ∧ cut G Y = cut G X := by
  intro R
  have hqB : q ∉ B := fun h => (mem_sdiff.mp (hBV h)).2 (mem_singleton_self q)
  have hBV' : B ⊆ G.vertices := fun x hx => (mem_sdiff.mp (hBV hx)).1
  obtain ⟨-, -, h2⟩ := Batch.one_group_claims_network G hV q J B U hU hBV hB
  obtain ⟨hside, -, hle⟩ := h2 t htJ htB X hX.1
  have hopt : OptimalPair G q t (X ∩ B) := ⟨hside, fun Y hY => hle.trans (hX.2 Y hY)⟩
  have heq : cut G (X ∩ B) = cut G X := le_antisymm hle (hX.2 _ hside)
  obtain ⟨hR, hback⟩ := region_value_transfer G q t B (X ∩ B) hV hqB hBV' hopt inter_subset_right
  refine ⟨hopt, inter_subset_right, heq, hR, fun Y hY => ?_⟩
  obtain ⟨h1, h2⟩ := hback Y hY
  exact ⟨h1, h2.trans heq⟩
