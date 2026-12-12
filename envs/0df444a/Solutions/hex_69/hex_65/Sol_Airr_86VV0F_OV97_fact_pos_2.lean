-- Prove2me | solution 2 for Airr_86VV0F.OV97.fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:42:40.499589+00:00
-- url     : https://prove2.me/submissions/60c30049-3ff3-4f56-9ef4-67be501b2c01

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos k) ih
