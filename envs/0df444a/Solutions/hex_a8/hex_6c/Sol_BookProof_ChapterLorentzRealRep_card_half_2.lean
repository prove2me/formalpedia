-- Prove2me | solution 2 for BookProof.ChapterLorentzRealRep.card_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:31.881975+00:00
-- url     : https://prove2.me/submissions/1692c008-cf88-4113-9528-260e6982af5f

-- Generated from ChapterLorentzRealRep.lean — theorem BookProof.ChapterLorentzRealRep.card_half
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Mathlib
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRep


open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega
theorem solution : (Finset.univ.image bHalf).card = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
