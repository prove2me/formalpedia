-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRepFull.bFullR_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:09:21.429951+00:00
-- url     : https://prove2.me/submissions/ae64f84c-ff9b-43d4-9e00-736684c138ee

-- Generated from ChapterLorentzRealRepFull.lean — solution of BookProof.ChapterLorentzRealRepFull.bFullR_linearIndependent
import Mathlib
import Definitions.hex_aa.hex_e3.Def_ChapterLorentzRealRepFull
import Theorems.hex_af.hex_1a.Thm_BookProof_ChapterLorentzRealRepFull_gram_fullR
import Theorems.hex_b5.hex_b7.Thm_BookProof_ChapterLorentzRealRep_linIndep_of_gram
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
open BookProof.ChapterLorentzRealRepFull



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega BookProof.ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepSum
open Module

set_option maxHeartbeats 1000000 in
theorem solution : LinearIndependent ℝ bFullR := linIndep_of_gram bFullR gram_fullR
