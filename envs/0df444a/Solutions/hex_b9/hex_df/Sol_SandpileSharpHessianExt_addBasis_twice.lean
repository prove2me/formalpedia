-- Prove2me | solution 1 for SandpileSharpHessianExt.addBasis_twice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:16:57.824096+00:00
-- url     : https://prove2.me/submissions/d3bd7e63-1ff5-4e3e-8357-de89f490892b

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {d : Nat} (k : Fin d) (c : Int) :
    addBasis (addBasis (zeroVec d) k c) k c = addBasis (zeroVec d) k (2 * c) := by
  funext m; unfold addBasis zeroVec; by_cases h : m = k <;> simp [h]; omega
