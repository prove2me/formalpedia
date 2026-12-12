-- Prove2me | solution 1 for QuditBH.even_matching_disjoint_fin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:02:06.309763+00:00
-- url     : https://prove2.me/submissions/37209b52-5e8a-4d46-9ffb-a9e8db71a2d5

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
import Theorems.hex_f7.hex_7a.Thm_QuditBH_mod_add_cancel_left

open QuditBH

theorem solution (r u v1 v2 : Nat)
    (hv1 : v1 < 2 * r - 1) (hv2 : v2 < 2 * r - 1)
    (hcol : evenEdgeColor (2 * r) u v1 = evenEdgeColor (2 * r) u v2) : v1 = v2 := by
  unfold evenEdgeColor at hcol
  have hv1_ne : v1 ≠ 2 * r - 1 := by omega
  have hv2_ne : v2 ≠ 2 * r - 1 := by omega
  simp only [hv1_ne, hv2_ne, ↓reduceIte] at hcol
  exact mod_add_cancel_left (2 * r - 1) u v1 v2 hv1 hv2 hcol
