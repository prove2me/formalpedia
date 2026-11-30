-- Prove2me | solution 1 for BookProof.ChapterCoherentOccupation.coherentOccupation_energy
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-08T23:13:02.890548+00:00
-- url     : https://prove2.me/submissions/7b81523b-865f-4f00-a4cc-aa27406155de

-- Generated from ChapterCoherentOccupation.lean — solution of BookProof.ChapterCoherentOccupation.coherentOccupation_energy
import Mathlib
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Theorems.hex_7f.hex_6c.Thm_BookProof_ChapterCoherentOccupation_coherentOccupation_hasSum_one
import Theorems.hex_33.hex_e5.Thm_BookProof_ChapterCoherentOccupation_coherentOccupation_hasSum_mean
open BookProof.ChapterCoherentOccupation



noncomputable section


open Real Nat ProbabilityTheory

set_option maxHeartbeats 1000000 in
theorem solution (lam : ℝ) :
    ∑' n : ℕ, ((n : ℝ) + 1 / 2) * coherentOccupation lam n = lam + 1 / 2 := by

  have h := (coherentOccupation_hasSum_mean lam).add
    ((coherentOccupation_hasSum_one lam).mul_left (1 / 2))
  rw [mul_one] at h
  exact (h.congr_fun fun n => by ring).tsum_eq
