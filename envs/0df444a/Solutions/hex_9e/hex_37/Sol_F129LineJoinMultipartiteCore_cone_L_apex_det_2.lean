-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.cone_L_apex_det
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:20:32.713792+00:00
-- url     : https://prove2.me/submissions/4f837d03-823b-4a4a-af24-f4a65aa5bc57

import Mathlib.Tactic.Ring

theorem solution (n r : Int) :
    (n + r - 1) * (r * (n + r)) - (-(r - 1) * (n + r)) * (-(n + r)) = n * (n + r) := by
  ring
