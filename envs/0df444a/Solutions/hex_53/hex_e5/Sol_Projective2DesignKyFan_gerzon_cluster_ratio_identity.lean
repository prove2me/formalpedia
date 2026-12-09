-- Prove2me | solution 1 for Projective2DesignKyFan.gerzon_cluster_ratio_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:29:45.247253+00:00
-- url     : https://prove2.me/submissions/f21b3dd7-c3f9-47cb-959f-f9f7cca5d1f1

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem solution (beta k : Int) :
    ((beta * k + 2) - beta * k) * (k * (beta * k - beta + 2))
    = 2 * k * ((beta * k + 2) - beta) := by
  have h1 : (beta * k + 2) - beta * k = 2 := by omega
  have h2 : (beta * k + 2) - beta = beta * k - beta + 2 := by omega
  rw [h1, h2, ← Int.mul_assoc]
