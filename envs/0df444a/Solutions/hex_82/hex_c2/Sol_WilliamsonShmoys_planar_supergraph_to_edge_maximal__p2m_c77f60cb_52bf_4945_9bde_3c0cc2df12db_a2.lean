-- Prove2me | solution 1 for WilliamsonShmoys.planar_supergraph_to_edge_maximal__p2m_c77f60cb_52bf_4945_9bde_3c0cc2df12db_a2
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:54:56.952421+00:00
-- url     : https://prove2.me/submissions/40a48052-1b2b-46dc-94c6-622a47f6cdc2

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

set_option autoImplicit false
theorem _root_.solution {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (hG : WilliamsonShmoys.HasPlanarDrawingOn G) : ∃ K : SimpleGraph V, (∀ u v, G.Adj u v → K.Adj u v) ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧ (∀ L : SimpleGraph V, (∀ u v, K.Adj u v → L.Adj u v) → WilliamsonShmoys.HasPlanarDrawingOn L → (∀ u v, L.Adj u v → K.Adj u v)) := by
  classical
  let graphs : Set (SimpleGraph V) := {K | G ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K}
  obtain ⟨K, hK, hmax⟩ := graphs.exists_max_image
    (fun L => L.edgeSet.ncard) (Set.toFinite _) ⟨G, le_rfl, hG⟩
  change G ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K at hK
  refine ⟨K, hK.1, hK.2, ?_⟩
  intro L hKL hL
  have leKL : K ≤ L := hKL
  have hcard := hmax L ⟨hK.1.trans leKL, hL⟩
  have he := Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono leKL) hcard
  exact SimpleGraph.edgeSet_subset_edgeSet.mp he.symm.subset

