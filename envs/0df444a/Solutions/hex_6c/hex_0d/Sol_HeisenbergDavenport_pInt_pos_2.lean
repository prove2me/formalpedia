-- Prove2me | solution 2 for HeisenbergDavenport.pInt_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:02:48.420227+00:00
-- url     : https://prove2.me/submissions/33289d22-1f32-4c74-a967-5530ca5b1bab

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) : 0 < pInt k := by
  unfold pInt
  omega
