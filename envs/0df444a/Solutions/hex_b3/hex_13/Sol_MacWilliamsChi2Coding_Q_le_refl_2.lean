-- Prove2me | solution 2 for MacWilliamsChi2Coding.Q.le_refl
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:38:45.17446+00:00
-- url     : https://prove2.me/submissions/d873f57d-99db-462b-946d-e362fc724d4a

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (a : Q) : Q.le a a := Int.le_refl _
