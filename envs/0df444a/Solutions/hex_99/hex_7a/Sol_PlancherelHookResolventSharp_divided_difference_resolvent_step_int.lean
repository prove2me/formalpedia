-- Prove2me | solution 1 for PlancherelHookResolventSharp.divided_difference_resolvent_step_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:09:12.073698+00:00
-- url     : https://prove2.me/submissions/1840fc31-ae5d-477a-bc04-ed5703c850fe

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (x1 xm z : Int) :
    (x1 - z) - (xm - z) = -(xm - x1) := by
  omega
