-- Prove2me | solution 2 for Airr_86VV0F.OV97.int_pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:44:54.148981+00:00
-- url     : https://prove2.me/submissions/a2f8e45a-4f7b-4ec6-9a1e-be154762ecdb

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution {n : Int} (hn : 0 < n) (k : Nat) : 0 < n ^ k := by
  induction k with
  | zero => simp
  | succ j ih => rw [Int.pow_succ]; exact Int.mul_pos ih hn
