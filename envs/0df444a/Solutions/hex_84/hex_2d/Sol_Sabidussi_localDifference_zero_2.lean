-- Prove2me | solution 2 for Sabidussi.localDifference_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:15.661014+00:00
-- url     : https://prove2.me/submissions/9d19fe70-986d-4931-b6f0-6f3e8090e357

import Mathlib
import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
import Definitions.hex_d0.hex_85.Def_Sabidussi_LocalPattern
set_option autoImplicit true
open Sabidussi
open scoped BigOperators
set_option maxHeartbeats 120000
theorem solution (c : Fin 3) :
    localDifference 0 c = doubleDifference (choiceColor c) := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
