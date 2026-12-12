-- Prove2me | solution 2 for SandpileSharpHessianExt.addBasis_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:14:02.809895+00:00
-- url     : https://prove2.me/submissions/0220e88f-af92-46f7-8a6b-e9070a6c01af

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {d : Nat} (k : Fin d) (c : Int) :
    addBasis (addBasis (zeroVec d) k c) k (-c) = zeroVec d := by
  funext m
  simp only [addBasis, zeroVec]
  by_cases h : m = k
  · simp [h]; omega
  · simp [h]
