-- Prove2me | solution 1 for HeisenbergSU3Chasms.heisenberg_lly_primal_dual_exact
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:03:15.046786+00:00
-- url     : https://prove2.me/submissions/c28cf4c0-ffcd-4610-9cc9-1e2303583e82

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution (d eps : Rat) (hd : d - 1 ≠ 0) :
    let deg := 2 * (d - 1)
    let w1_primal := (1 - eps - eps / deg) + 3 * (d - 1) * eps / deg
    let delta_e := 1 + (d - 2) * 0 + (d - 1) * (-1)
    let delta_u := -1 - (d - 2) + (d - 1)
    w1_primal = 1 + eps * (d - 2) / deg ∧ delta_e - delta_u = -(d - 2) := by
  first
    | (intros; grind)
    | grind
    | (intros; simp only []; grind)
    | (intro p q disc lam; subst_vars; grind)
    | (simp only []; decide)
