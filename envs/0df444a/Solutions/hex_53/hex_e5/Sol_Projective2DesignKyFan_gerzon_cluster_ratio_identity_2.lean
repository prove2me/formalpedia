-- Prove2me | solution 2 for Projective2DesignKyFan.gerzon_cluster_ratio_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:29:50.00978+00:00
-- url     : https://prove2.me/submissions/361d64fd-99b2-4e07-8d99-a12685eb706b

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Projective2DesignKyFan

theorem solution (beta k : Int) :
    ((beta * k + 2) - beta * k) * (k * (beta * k - beta + 2))
    = 2 * k * ((beta * k + 2) - beta) := by
  ring
