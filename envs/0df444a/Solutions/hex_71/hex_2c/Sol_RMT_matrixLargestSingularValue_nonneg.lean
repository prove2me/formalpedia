-- Prove2me | solution 1 for RMT.matrixLargestSingularValue_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:07:41.31315+00:00
-- url     : https://prove2.me/submissions/d0174511-89f1-43b9-89f7-21b3477c56c7

import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open HansonWright RMT
theorem _root_.solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixLargestSingularValue A := by
  exact A.toEuclideanLin.singularValues_nonneg 0

