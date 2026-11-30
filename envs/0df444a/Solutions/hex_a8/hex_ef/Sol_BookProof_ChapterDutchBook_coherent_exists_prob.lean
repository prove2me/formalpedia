-- Prove2me | solution 1 for BookProof.ChapterDutchBook.coherent_exists_prob
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T06:25:29.382297+00:00
-- url     : https://prove2.me/submissions/bbb28db2-5b20-4bd1-9417-3ebe6f662b63

-- Generated from ChapterDutchBook.lean — solution of BookProof.ChapterDutchBook.coherent_exists_prob
import Mathlib
import Definitions.hex_40.hex_84.Def_ChapterDutchBook
import Theorems.hex_83.hex_32.Thm_BookProof_ChapterDutchBook_Coherent_nonneg
import Theorems.hex_0e.hex_e3.Thm_BookProof_ChapterDutchBook_Coherent_univ
import Theorems.hex_df.hex_d7.Thm_BookProof_ChapterDutchBook_Coherent_represents_singleton
open BookProof.ChapterDutchBook



open scoped BigOperators
open Finset


variable {Ω : Type*} [DecidableEq Ω]

variable {Ω : Type*} [DecidableEq Ω]

set_option maxHeartbeats 1000000 in
theorem solution [Fintype Ω] {Pr : Finset Ω → ℝ} (h : Coherent Pr) :
    ∃ p : Ω → ℝ, IsProb p ∧ Represents Pr p := by

  refine ⟨fun ω => Pr {ω}, ⟨fun ω => h.nonneg _, ?_⟩, fun A => h.represents_singleton A⟩
  have h2 := h.represents_singleton (Finset.univ : Finset Ω)
  have h1 := h.univ
  rw [h2] at h1
  simpa using h1
