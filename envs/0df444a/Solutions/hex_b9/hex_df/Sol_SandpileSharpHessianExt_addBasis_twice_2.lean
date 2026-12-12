-- Prove2me | solution 2 for SandpileSharpHessianExt.addBasis_twice
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:14:35.821498+00:00
-- url     : https://prove2.me/submissions/0a455e07-e137-40af-80ca-f22f619a4cdb

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {d : Nat} (k : Fin d) (c : Int) :
    addBasis (addBasis (zeroVec d) k c) k c = addBasis (zeroVec d) k (2 * c) := by
  funext m
  simp only [addBasis, zeroVec]
  by_cases h : m = k
  · simp [h]; omega
  · simp [h]
