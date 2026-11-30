-- Prove2me | solution 1 for WilliamsonShmoys.exists_maximal_drawable_supergraph__p2m_16f13def_1905_44d4_887c_a7f874e9f4a3_a2
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:55:00.242415+00:00
-- url     : https://prove2.me/submissions/a92499c2-bcd3-4752-b7fc-79ea83a15c86

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas


open WilliamsonShmoys
set_option autoImplicit false
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V) (hdraw : HasPlanarDrawingOn L) :
    letI : ∀ G : SimpleGraph V, DecidableRel G.Adj := fun G => Classical.decRel G.Adj
    ∃ M : SimpleGraph V,
      L.edgeFinset ⊆ M.edgeFinset ∧
      HasPlanarDrawingOn M ∧
      ∀ N : SimpleGraph V,
        M.edgeFinset ⊆ N.edgeFinset →
        HasPlanarDrawingOn N →
        M.edgeFinset = N.edgeFinset := by
  classical
  let graphs : Set (SimpleGraph V) := {K | L ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K}
  obtain ⟨M, hM, hmax⟩ := graphs.exists_max_image
    (fun K => K.edgeSet.ncard) (Set.toFinite _) ⟨L, le_rfl, hdraw⟩
  change L ≤ M ∧ WilliamsonShmoys.HasPlanarDrawingOn M at hM
  refine ⟨M, SimpleGraph.edgeFinset_mono hM.1, hM.2, ?_⟩
  intro N hMN hN
  have leMN : M ≤ N := SimpleGraph.edgeFinset_subset_edgeFinset.mp hMN
  have hcard := hmax N ⟨hM.1.trans leMN, hN⟩
  have he := Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono leMN) hcard
  have he' : M = N := SimpleGraph.edgeSet_injective he
  subst N
  rfl

