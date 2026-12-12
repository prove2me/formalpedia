-- Prove2me | solution 1 for CliffordSchurWeyl.thm34_n2_full_separation_ladder
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:35:55.924702+00:00
-- url     : https://prove2.me/submissions/be429b29-b3ea-4e7a-8787-0838cb975370

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution :
    (-1 * 36 < -11 * 3) ∧
    (-11 * 25 < -7 * 36) ∧
    (-7 * 5 < -1 * 25) ∧
    (-1 < 0) ∧
    (0 < 7) ∧
    (7 * 15 < 1 * 135) ∧
    (1 * 5 < 1 * 15) ∧
    (1 * 15 < 7 * 5) ∧
    (7 < 11) ∧
    (11 < 15) := by
  decide
