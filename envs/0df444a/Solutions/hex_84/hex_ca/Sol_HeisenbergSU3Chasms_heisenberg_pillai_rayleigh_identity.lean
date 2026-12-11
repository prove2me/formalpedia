-- Prove2me | solution 1 for HeisenbergSU3Chasms.heisenberg_pillai_rayleigh_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:03:51.4227+00:00
-- url     : https://prove2.me/submissions/7f694129-95f1-4061-ade4-e423cff0a313

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution (d P : Rat) (hd : d - 1 ≠ 0) :
    (((d + 2) / 2) * (d - 1) - 2 * (d - 1) * (d - 1) + 2 * (P - 2 * d + 1)) / (d - 1) =
    -3 * (d - 2) / 2 + 2 * (P - 2 * d + 1) / (d - 1) := by
  first
    | (intros; grind)
    | grind
    | (intros; simp only []; grind)
    | (intro p q disc lam; subst_vars; grind)
    | (simp only []; decide)
