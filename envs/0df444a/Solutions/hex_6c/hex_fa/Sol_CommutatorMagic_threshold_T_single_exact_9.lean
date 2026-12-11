-- Prove2me | solution 1 for CommutatorMagic.threshold_T_single_exact_9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:39:02.729273+00:00
-- url     : https://prove2.me/submissions/72e69729-987b-4089-8c33-21f6af2ab5dc

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    15 * (11 : Nat) ^ 8 > (15 : Nat) ^ 8 ∧
    15 * (11 : Nat) ^ 9 < (15 : Nat) ^ 9 := by
  decide
