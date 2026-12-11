-- Prove2me | solution 1 for YMGlueballRatio.noncube_cluster_ten_floor_extra_spatial
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:24:06.4866+00:00
-- url     : https://prove2.me/submissions/49de602f-3540-4593-a2c4-70dcfa1097bc

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6
import Theorems.hex_47.hex_a7.Thm_YMGlueballRatio_noncube_incidence_pair_bound

open YMGlueballRatio

theorem solution (k : Nat) (hk : k >= 1)
    (hpair : 3 * k <= k * (k - 1)) : 6 + k >= 10 := by
  have h4 := noncube_incidence_pair_bound k hk hpair
  omega
