-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.cone_Q_border_eval
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:32:04.123148+00:00
-- url     : https://prove2.me/submissions/7070de10-47d8-4bc6-a869-09f4d7aebb07

import Mathlib.Tactic.Ring

theorem solution (n r : Int) :
    (n + r - 1) * r - (r - 1) * (n + r - 2) = n + 2 * r - 2 := by
  ring
