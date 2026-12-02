-- Prove2me | solution 2 for WilliamsonShmoys.planar_add_edge_between_nonreachable_vertices__p2m_71ebc69f_78e1_4174_9ed9_e68a3e8da3bb_a1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:57:34.525154+00:00
-- url     : https://prove2.me/submissions/7d1ca0b7-e1ab-46ec-8422-791fca91773f

import Theorems.hex_a0.hex_18.Thm_WilliamsonShmoys_planar_drawable_edge_upper_bound
import Theorems.hex_45.hex_4b.Thm_WilliamsonShmoys_exists_planar_tight_supergraph
import Theorems.hex_d3.hex_83.Thm_WilliamsonShmoys_planar_augment_unreachable_pair_e285668e
import Theorems.hex_64.hex_0a.Thm_WilliamsonShmoys_connected_planar_drawing_euler_formula
import Theorems.hex_e9.hex_97.Thm_WilliamsonShmoys_hasPlanarDrawingOn_of_le
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Mathlib.Tactic

set_option maxHeartbeats 400000

open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V) (u v : V)
    (hsep : ¬ N.Reachable u v) (hN : HasPlanarDrawingOn N) :
    ∃ P : SimpleGraph V, N ≤ P ∧ P ≠ N ∧ HasPlanarDrawingOn P  := by
  classical
  have huv : u ≠ v := fun e => hsep (e ▸ SimpleGraph.Reachable.refl _)
  obtain ⟨M, m1, m2, m3⟩ := WilliamsonShmoys.planar_augment_unreachable_pair_e285668e N hN u v huv hsep
  refine ⟨M, ?_⟩
  repeat' apply And.intro
  all_goals first
    | assumption
    | exact lt_of_le_of_ne m1 (Ne.symm m2)
    | exact (lt_of_le_of_ne m1 (Ne.symm m2))
    | (intro h; exact m2 (le_antisymm h m1))
    | exact Ne.symm m2
    | exact fun a b h => m1 h
    | exact SimpleGraph.edgeSet_mono m1
    | exact SimpleGraph.edgeSet_ssubset_edgeSet.2 (lt_of_le_of_ne m1 (Ne.symm m2))
    | exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono m1) (Set.toFinite _)
    | exact Finset.card_le_card (SimpleGraph.edgeFinset_mono m1)
    | (intro h; exact m2 (le_antisymm h m1))

