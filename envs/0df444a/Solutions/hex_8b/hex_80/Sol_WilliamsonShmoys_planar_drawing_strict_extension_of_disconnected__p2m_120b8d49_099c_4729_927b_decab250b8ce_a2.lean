-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_strict_extension_of_disconnected__p2m_120b8d49_099c_4729_927b_decab250b8ce_a2
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T15:33:55.726576+00:00
-- url     : https://prove2.me/submissions/ebf987f7-2517-4f77-8170-1ea61d0d33e4

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn


open WilliamsonShmoys

set_option autoImplicit false
theorem _root_.solution : ¬ (∀ {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : HasPlanarDrawingOn H)
    (hDisconnected : ¬ H.Connected), ∃ K : SimpleGraph V, H < K ∧ HasPlanarDrawingOn K) := by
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
  have hn : ¬ G.Connected := by
    intro hc
    obtain ⟨v⟩ := hc.nonempty
    exact Fin.elim0 v
  obtain ⟨K, hlt, _⟩ := @h (Fin 0) inferInstance inferInstance G hG hn
  have heq : K = G := by
    ext u v
    exact Fin.elim0 u
  rw [heq] at hlt
  exact (lt_irrefl _) hlt

