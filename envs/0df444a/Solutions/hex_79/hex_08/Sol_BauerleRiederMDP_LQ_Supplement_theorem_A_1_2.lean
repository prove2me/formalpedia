-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_A_1_2
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-29T12:59:06.293367+00:00
-- url     : https://prove2.me/submissions/62caf6d0-715d-4523-8cf2-2a73e98997ff

import Mathlib

theorem solution {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    (v : M → EReal) (hv : UpperSemicontinuous v) :
    ∃ b : M, v b = ⨆ x, v x := by
  obtain ⟨b, -, hb⟩ := (hv.upperSemicontinuousOn Set.univ).exists_isMaxOn
    Set.univ_nonempty isCompact_univ
  refine ⟨b, le_antisymm ?_ ?_⟩
  · exact le_iSup v b
  · refine iSup_le fun x => ?_
    simpa using hb (Set.mem_univ x)
