-- Prove2me | solution 1 for ProductObservables.sum_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:22:41.422513+00:00
-- url     : https://prove2.me/submissions/b5204b2b-275c-40dc-bb5c-cffa63e07a8e

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs
namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem _root_.solution (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + B).IsHermitian := by
  exact hA.add hB
end ProductObservables
