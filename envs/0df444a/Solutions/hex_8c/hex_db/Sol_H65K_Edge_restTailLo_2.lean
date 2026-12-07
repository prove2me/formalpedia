-- Prove2me | solution 2 for H65K.Edge.restTailLo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:20.887592+00:00
-- url     : https://prove2.me/submissions/ad451a35-dba1-4f48-b193-c3d1d046147a

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    finalLoOK ((E.pc (E.m - 1)).kk - (E.pc 0).kk) E.qhi0 E.qlo1 E.Lo = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
