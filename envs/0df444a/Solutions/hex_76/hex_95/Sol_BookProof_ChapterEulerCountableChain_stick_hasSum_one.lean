-- Prove2me | solution 1 for BookProof.ChapterEulerCountableChain.stick_hasSum_one
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T06:43:47.771176+00:00
-- url     : https://prove2.me/submissions/43f2dfed-847d-4ae4-b2b2-6aeec6c961ab

-- Generated from ChapterEulerCountableChain.lean — solution of BookProof.ChapterEulerCountableChain.stick_hasSum_one
import Mathlib
import Definitions.hex_1a.hex_e9.Def_ChapterEulerCountableChain
import Theorems.hex_3c.hex_4e.Thm_BookProof_ChapterEulerCountableChain_stickProb_nonneg
import Theorems.hex_4c.hex_cc.Thm_BookProof_ChapterEulerCountableChain_partial_sum
open BookProof.ChapterEulerCountableChain



open scoped BigOperators
open Filter Topology

set_option maxHeartbeats 1000000 in
theorem solution (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1)
    (htail : Tendsto (stickTail c) atTop (𝓝 0)) :
    HasSum (stickProb c) 1 := by

  rw [hasSum_iff_tendsto_nat_of_nonneg (stickProb_nonneg c hc) 1]
  have heq : (fun n => ∑ i ∈ Finset.range n, stickProb c i)
      = (fun n => 1 - stickTail c n) := funext (partial_sum c)
  rw [heq]
  have h0 : Tendsto (fun n => 1 - stickTail c n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub htail
  simpa using h0
