-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_euler_certificate__p2m_10555cd3_1e32_4780_a0c9_e859a324fd87_a1
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T11:25:07.848918+00:00
-- url     : https://prove2.me/submissions/ead06772-08cd-42b0-8412-1d23d1da98b4

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lemmas
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn


open WilliamsonShmoys
theorem _root_.solution : ¬ (∀ {U : Type} [Fintype U] [LinearOrder U]
    (K : SimpleGraph U)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn K), ∃ m' f : Nat,
      K.edgeSet.ncard ≤ m' ∧
      Fintype.card U + f = m' + 2 ∧
      3 * f ≤ 2 * m') := by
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
  obtain ⟨m, f, _, heq, htri⟩ := @h (Fin 0) inferInstance inferInstance G hG
  simp only [Fintype.card_fin, Nat.zero_add] at heq
  omega

