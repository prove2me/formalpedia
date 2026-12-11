-- Prove2me | solution 1 for CommutatorMagic.magic_wall_iff_one_fifteenth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:38:46.146622+00:00
-- url     : https://prove2.me/submissions/d8f6508d-aa68-40dc-8763-89718b6e90aa

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (num den : Int) :
    (3 * (den + num) * 225 ≤ 9 * 5 * 16 * den) ↔ (15 * num ≤ den) :=
  ⟨by omega, by omega⟩
