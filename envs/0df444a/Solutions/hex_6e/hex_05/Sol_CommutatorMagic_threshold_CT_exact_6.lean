-- Prove2me | solution 1 for CommutatorMagic.threshold_CT_exact_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:39:19.251717+00:00
-- url     : https://prove2.me/submissions/b9ab5ba5-dc87-4800-ab52-7131a8ebad31

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    15 * (3 : Nat) ^ 5 > (5 : Nat) ^ 5 ∧
    15 * (3 : Nat) ^ 6 < (5 : Nat) ^ 6 := by
  decide
