-- Prove2me | solution 1 for SandpileSharpHessianExt.addBasis_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:15:36.267763+00:00
-- url     : https://prove2.me/submissions/a4bb9c2b-3dbb-4c50-ae60-e1aaca452efa

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {d : Nat} (k : Fin d) (c : Int) :
    addBasis (addBasis (zeroVec d) k c) k (-c) = zeroVec d := by
  funext m; unfold addBasis zeroVec; by_cases h : m = k <;> simp [h]; omega
