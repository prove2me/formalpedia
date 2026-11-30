-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRepSum.gram_halfPsR
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:14:22.677173+00:00
-- url     : https://prove2.me/submissions/eca2fdc1-e0ac-4302-9179-c85847d13028

-- Generated from ChapterLorentzRealRepSum.lean — solution of BookProof.ChapterLorentzRealRepSum.gram_halfPsR
import Mathlib
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
import Theorems.hex_fd.hex_0a.Thm_BookProof_ChapterLorentzRealRepSum_gram_halfPs
import Theorems.hex_29.hex_de.Thm_BookProof_ChapterLorentzRealRep_castR_mul
import Theorems.hex_be.hex_c6.Thm_BookProof_ChapterLorentzRealRep_castR_trace
import Theorems.hex_e7.hex_b4.Thm_BookProof_ChapterLorentzRealRep_castR_transpose
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepSum



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega BookProof.ChapterLorentzRealRep
open Module

set_option maxHeartbeats 1000000 in
theorem solution : ∀ (i j : Fin 4), ((bHalfR i)ᵀ * bPsR j).trace = (0 : ℝ) := by

  intro i j
  rw [bHalfR, bPsR, ← castR_transpose, ← castR_mul, castR_trace, gram_halfPs]
  norm_num
