-- Prove2me | solution 1 for RMT.matrixSmallestSingularValue_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:07:43.063158+00:00
-- url     : https://prove2.me/submissions/e92d6e5e-6f0d-45fb-81d2-9951da9a04d5

import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open HansonWright RMT
theorem _root_.solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixSmallestSingularValue A := by
  exact A.toEuclideanLin.singularValues_nonneg (n - 1)

