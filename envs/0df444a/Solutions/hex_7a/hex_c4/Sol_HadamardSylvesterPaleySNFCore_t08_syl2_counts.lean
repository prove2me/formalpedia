-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t08_syl2_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:57:00.053748+00:00
-- url     : https://prove2.me/submissions/51f4c8b9-08c0-422b-9e11-bcfa23c24e3c

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    (6 + 2 : Nat) = hadGraphOrder 2 ∧ (2 + 2 + 1 + 3 : Nat) = hadGraphOrder 2 := by decide
