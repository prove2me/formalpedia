-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respects_iff_inside_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:49:27.906711+00:00
-- url     : https://prove2.me/submissions/7e7dc210-8195-44ce-94c0-31a3cc92282c

import Mathlib
import Theorems.hex_2b.hex_0a.Thm_DirectedGlobalMincut_Sampling_tree_arcs_count_identity
import Theorems.hex_5b.hex_ca.Thm_DirectedGlobalMincut_Sampling_arborescence_crosses

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hr : r ∉ S) :
    (OneRespects G T S ↔
      (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).card + 1 = S.card) ∧
    (S.Nonempty → (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).card + 1 ≤ S.card) := by
  have h := tree_arcs_count_identity G r T hT S hr
  unfold OneRespects
  refine ⟨⟨fun h1 => by omega, fun h1 => by omega⟩, fun hne => ?_⟩
  have := arborescence_crosses G r T hT S ⟨hne, hr⟩
  omega
