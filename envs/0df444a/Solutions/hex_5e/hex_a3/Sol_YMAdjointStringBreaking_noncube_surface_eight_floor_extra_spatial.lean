-- Prove2me | solution 1 for YMAdjointStringBreaking.noncube_surface_eight_floor_extra_spatial
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:28:52.451025+00:00
-- url     : https://prove2.me/submissions/43169f39-2d20-4115-be8a-31d296c31a60

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ
import Theorems.hex_d3.hex_04.Thm_YMAdjointStringBreaking_noncube_incidence_pair_bound

open YMAdjointStringBreaking

theorem solution (k : Nat) (hk : 1 <= k)
    (hpair : 3 * k <= k * (k - 1)) : 8 <= 4 + k := by
  have h4 : 4 <= k := noncube_incidence_pair_bound k hk hpair
  exact Nat.add_le_add_left h4 4
