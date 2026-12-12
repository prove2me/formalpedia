-- Prove2me | solution 1 for QuditBH.even_matching_disjoint_inf
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:01:32.578604+00:00
-- url     : https://prove2.me/submissions/2a927890-448e-4af9-a572-d09378b56c3b

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
import Theorems.hex_a3.hex_c6.Thm_QuditBH_mul_two_mod_odd_inj

open QuditBH

theorem solution (r u1 u2 : Nat) (hr : 1 <= r)
    (hu1 : u1 < 2 * r - 1) (hu2 : u2 < 2 * r - 1)
    (hcol : evenEdgeColor (2 * r) u1 (2 * r - 1) = evenEdgeColor (2 * r) u2 (2 * r - 1)) :
    u1 = u2 := by
  unfold evenEdgeColor at hcol
  simp only [↓reduceIte] at hcol
  have hm : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
  rw [hm] at hcol hu1 hu2
  exact mul_two_mod_odd_inj (r - 1) u1 u2 hu1 hu2 hcol
