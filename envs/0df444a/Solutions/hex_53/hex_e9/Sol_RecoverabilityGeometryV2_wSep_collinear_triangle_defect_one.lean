-- Prove2me | solution 1 for RecoverabilityGeometryV2.wSep_collinear_triangle_defect_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:48:56.705915+00:00
-- url     : https://prove2.me/submissions/38e438d2-1c5b-4555-95e3-54d0e3aa6321

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (i j k : Nat) (hij : i < j) (hjk : j < k) :
    (wSep i k : Int) - (wSep i j : Int) - (wSep j k : Int) = 1 := by
  have hik : i < k := Nat.lt_trans hij hjk
  simp [wSep, hij, hjk, hik]
  omega
