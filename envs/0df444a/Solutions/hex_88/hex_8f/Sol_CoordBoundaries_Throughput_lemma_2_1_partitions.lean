-- Prove2me | solution 1 for CoordBoundaries.Throughput.lemma_2_1_partitions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:07:54.484443+00:00
-- url     : https://prove2.me/submissions/5e2b2cbd-e6c9-4d28-904c-84c7b5324e21

import Mathlib
import Definitions.hex_e0.hex_79.Def_CoordBoundaries_Throughput_Partition
import Definitions.hex_7e.hex_dc.Def_CB_32
import Definitions.hex_8b.hex_67.Def_CB_39

open Classical CongruencyTU

open CoordBoundaries.Throughput in
theorem solution :
    ∀ m : ℕ, 1 ≤ m → ∀ q : ℕ, 100 ≤ q → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ I : Instance, I.Valid → I.m = m →
      ∀ Δ : ℕ, 1 ≤ Δ → 5 * K₀ * Δ * (2 * K₀ * q ^ 7) ^ q ≤ OPT I →
        ∃ cs : List (Partition I.T × ℕ), cs.length ≤ q ∧
          (∀ cd ∈ cs, 1 ≤ cd.2 ∧ cd.2 ≤ Δ * (2 * K₀ * q ^ 7) ^ q) ∧
          ∃ cd ∈ cs, ∃ O : Sched I, cd.1.Certifies q Δ cd.2 O := by
  intro m hm q hq
  obtain ⟨K₀, hK, h⟩ := CoordBoundaries.Throughput.MRG.merge_main _ _
    CoordBoundaries.Throughput.StructCOR.corSpec_K0 m hm q hq
  exact ⟨K₀, hK, fun I hI hIm Δ hΔ hb => ⟨_, h I hI hIm Δ hΔ hb⟩⟩
