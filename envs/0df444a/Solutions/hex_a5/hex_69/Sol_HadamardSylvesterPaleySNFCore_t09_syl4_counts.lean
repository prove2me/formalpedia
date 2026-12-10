-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t09_syl4_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:57:11.269917+00:00
-- url     : https://prove2.me/submissions/fc0ab34c-08e5-44e7-9b8c-63119c293b3f

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    (8 + 2 + 6 : Nat) = hadGraphOrder 4 ∧ (2 + 2 + 1 + 11 : Nat) = hadGraphOrder 4 := by decide
