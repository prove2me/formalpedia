-- Prove2me | solution 1 for BookProof.ChapterIrreversible.entropy_bornDist_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:16:19.249988+00:00
-- url     : https://prove2.me/submissions/1f197055-46fc-4b75-bf77-c07c9cc033b2

-- Generated from ChapterIrreversible.lean — solution of BookProof.ChapterIrreversible.entropy_bornDist_eq_zero_iff
import Mathlib
import Definitions.hex_15.hex_3c.Def_ChapterIrreversible
import Theorems.hex_3f.hex_b0.Thm_BookProof_ChapterIrreversible_bornDist_nonneg
import Theorems.hex_55.hex_30.Thm_BookProof_ChapterIrreversible_bornDist_sum
import Theorems.hex_5f.hex_9e.Thm_BookProof_ChapterIrreversible_entropy_eq_zero_iff_pointMass
import Theorems.hex_6f.hex_3e.Thm_BookProof_ChapterIrreversible_isPointMass_bornDist_iff
open BookProof.ChapterIrreversible



open scoped BigOperators
open Finset


variable {n : ℕ}

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (v : Fin n → ℂ) (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    entropy (bornDist v) = 0 ↔ IsDeterministicColumn v :=
  (entropy_eq_zero_iff_pointMass (bornDist v) (bornDist_nonneg v)
      (bornDist_sum v hv)).trans (isPointMass_bornDist_iff v hv)
