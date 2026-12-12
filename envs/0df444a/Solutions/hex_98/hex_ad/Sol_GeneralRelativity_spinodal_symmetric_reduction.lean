-- Prove2me | solution 1 for GeneralRelativity.spinodal_symmetric_reduction
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-11T22:52:01.868272+00:00
-- url     : https://prove2.me/submissions/c78293b4-c329-4a37-9b17-9435c9a1a678

import Mathlib
import Definitions.hex_8e.hex_5e.Def_GeometricThermodynamics

open GeneralRelativity in
theorem _root_.solution (a b c K gamma : Real) :
    spinodal a b c K gamma 0 0 0 ↔ 2 * a * K = 0 := by
  unfold spinodal hessian
  simp [Matrix.det_fin_two]
