-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRepFull.gram_fullR
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:08:55.991269+00:00
-- url     : https://prove2.me/submissions/07c1872b-21d9-46b1-abdf-b1c7e9d7da09

-- Generated from ChapterLorentzRealRepFull.lean — solution of BookProof.ChapterLorentzRealRepFull.gram_fullR
import Mathlib
import Definitions.hex_aa.hex_e3.Def_ChapterLorentzRealRepFull
import Theorems.hex_02.hex_6e.Thm_BookProof_ChapterLorentzRealRepFull_gram_full
import Theorems.hex_29.hex_de.Thm_BookProof_ChapterLorentzRealRep_castR_mul
import Theorems.hex_be.hex_c6.Thm_BookProof_ChapterLorentzRealRep_castR_trace
import Theorems.hex_e7.hex_b4.Thm_BookProof_ChapterLorentzRealRep_castR_transpose
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepFull



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega BookProof.ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepSum
open Module

set_option maxHeartbeats 1000000 in
theorem solution :
    ∀ i j : Fin 16, ((bFullR i)ᵀ * bFullR j).trace = if i = j then (4 : ℝ) else 0 := by

  intro i j
  rw [bFullR, bFullR, ← castR_transpose, ← castR_mul, castR_trace, gram_full]
  split_ifs <;> norm_num
