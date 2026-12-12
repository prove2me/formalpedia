-- Prove2me | solution 1 for Airr_86VV0F.OV97.fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:33:05.525235+00:00
-- url     : https://prove2.me/submissions/b64a1661-3cb2-4133-9fcc-922aacb3a463

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
