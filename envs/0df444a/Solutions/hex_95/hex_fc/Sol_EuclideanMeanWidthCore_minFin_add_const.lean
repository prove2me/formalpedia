-- Prove2me | solution 1 for EuclideanMeanWidthCore.minFin_add_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:57:00.481966+00:00
-- url     : https://prove2.me/submissions/afa8caf5-aadc-4dee-a02e-eeb6f3dee84b

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (f : Fin (n + 1) → Int) (c : Int) :
    minFin n (fun i => f i + c) = minFin n f + c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [minFin, ih]
    omega
