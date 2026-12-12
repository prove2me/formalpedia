-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebU0_rec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:41:09.289578+00:00
-- url     : https://prove2.me/submissions/5a1b6707-4897-4465-a82f-7cb256941ae9

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution (x : Int) :
    ∀ k : Nat, chebU0 (k + 2) x = 2 * x * chebU0 (k + 1) x - chebU0 k x
  | 0 => by simp [chebU0, chebU]
  | _ + 1 => rfl
