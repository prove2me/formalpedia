-- Prove2me | solution 2 for HeisenbergDavenport.hmul_one_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:04:24.781078+00:00
-- url     : https://prove2.me/submissions/f57b930f-1c66-48e0-ba8e-8a3136619422

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) (u : HElem) : hmul k u hone = u := by
  unfold hmul hone det2
  cases u
  simp
