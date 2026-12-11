-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm1_elemSym2_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:45:40.410253+00:00
-- url     : https://prove2.me/submissions/fabe0474-f753-4325-b472-497e4daea335

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
open SphericalTomaszewskiAll24
theorem solution : ∀ (xs : List Int),
    2 * elemSym2 xs + (xs.map (fun x => x * x)).sum = xs.sum * xs.sum := by
  intro xs
  induction xs with
  | nil => simp [elemSym2]
  | cons x xs ih =>
    simp only [elemSym2, List.map_cons, List.sum_cons]
    nlinarith [ih]
