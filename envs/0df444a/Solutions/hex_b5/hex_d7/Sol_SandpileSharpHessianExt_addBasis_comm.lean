-- Prove2me | solution 1 for SandpileSharpHessianExt.addBasis_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:18:06.963794+00:00
-- url     : https://prove2.me/submissions/8dcdd42c-902f-40e0-846d-c09b02fa1c59

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {d : Nat} {i j : Fin d} (hij : i ≠ j) (ci cj : Int) :
    addBasis (addBasis (zeroVec d) i ci) j cj = addBasis (addBasis (zeroVec d) j cj) i ci := by
  funext m; unfold addBasis zeroVec
  by_cases h1 : m = i <;> by_cases h2 : m = j
  · exact absurd (h1.symm.trans h2) hij
  · have : ¬ i = j := hij
    simp [h1, h2, this]
  · have : ¬ j = i := fun h => hij h.symm
    simp [h1, h2, this]
  · simp [h1, h2]
