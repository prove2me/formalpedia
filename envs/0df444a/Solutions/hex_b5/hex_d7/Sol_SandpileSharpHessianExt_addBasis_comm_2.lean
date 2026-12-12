-- Prove2me | solution 2 for SandpileSharpHessianExt.addBasis_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:14:47.171027+00:00
-- url     : https://prove2.me/submissions/7536dda2-5a58-4d9f-a0db-3c1637d482af

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {d : Nat} {i j : Fin d} (hij : i ≠ j) (ci cj : Int) :
    addBasis (addBasis (zeroVec d) i ci) j cj = addBasis (addBasis (zeroVec d) j cj) i ci := by
  funext m
  simp only [addBasis, zeroVec]
  by_cases hi : m = i
  · subst hi
    have hne : m ≠ j := hij
    simp [hne]
  · by_cases hj : m = j
    · subst hj; simp [hi]
    · simp [hi, hj]
