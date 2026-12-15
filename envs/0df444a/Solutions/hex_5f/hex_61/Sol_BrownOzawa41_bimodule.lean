-- Prove2me | solution 1 for BrownOzawa41.bimodule
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:12.450436+00:00
-- url     : https://prove2.me/submissions/c2baa514-8b98-481f-b5a9-7988d3f54fb5

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
theorem solution (x : SkewMonoidAlgebra A G) (a b : A) :
    expect (single 1 a * x * single 1 b) = a * expect x * b := by
  simp [expect]
