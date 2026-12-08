-- Prove2me | solution 1 for UFThreshold.proposition_S6
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T08:40:18.059406+00:00
-- url     : https://prove2.me/submissions/9d234c50-9a9c-4f0e-9a1f-1183eb3a2788

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

open UFThreshold

/-! Solution to `UFThreshold.proposition_S6` (Yoshida, Lake, Yamasaki, arXiv:2602.20238v2). Two distinct clusters sharing an edge e: an edge f in one but not the other is within D of e (diameter) yet farther than B >= D from e (separation). No reused code. -/

theorem solution {V : Type*} (G : SimpleGraph V) (N : Set G.edgeSet) (D B : ℝ)
    (C C' : Set G.edgeSet) (hC : IsClusterIn G N D B C) (hC' : IsClusterIn G N D B C')
    (hBD : D ≤ B) (hne : C ≠ C') : Disjoint C C' := by
  rw [Set.disjoint_left]
  intro e heC heC'
  apply hne
  ext f
  constructor
  · intro hfC
    by_contra hfC'
    -- f ∈ N \ C', e ∈ C'
    obtain ⟨n, hn, hnD⟩ := hC.2.1 f hfC e heC
    exact hC'.2.2 f ⟨hC.1 hfC, hfC'⟩ e heC' ⟨n, hn, hnD.trans hBD⟩
  · intro hfC'
    by_contra hfC
    obtain ⟨n, hn, hnD⟩ := hC'.2.1 f hfC' e heC'
    exact hC.2.2 f ⟨hC'.1 hfC', hfC⟩ e heC ⟨n, hn, hnD.trans hBD⟩
