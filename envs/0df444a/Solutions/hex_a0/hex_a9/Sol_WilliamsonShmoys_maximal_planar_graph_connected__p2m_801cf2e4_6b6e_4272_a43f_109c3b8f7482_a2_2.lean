-- Prove2me | solution 2 for WilliamsonShmoys.maximal_planar_graph_connected__p2m_801cf2e4_6b6e_4272_a43f_109c3b8f7482_a2
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T15:33:53.335573+00:00
-- url     : https://prove2.me/submissions/2f9b3e2e-5a26-4ba4-9154-a049f0c28be9

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn


open WilliamsonShmoys
theorem _root_.solution : ¬ (∀ {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V,
      (∀ u v, K.Adj u v → L.Adj u v) →
      HasPlanarDrawingOn L →
      ∀ u v, L.Adj u v → K.Adj u v), K.Connected) := by
  intro h
  let G : SimpleGraph (Fin 0) := ⊥
  have hG : WilliamsonShmoys.HasPlanarDrawingOn G := by
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  have hc := @h (Fin 0) inferInstance inferInstance G hG
    (fun _ _ _ u _ _ => Fin.elim0 u)
  obtain ⟨v⟩ := hc.nonempty
  exact Fin.elim0 v

