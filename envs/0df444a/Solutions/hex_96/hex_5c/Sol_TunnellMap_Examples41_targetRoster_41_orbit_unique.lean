-- Prove2me | solution 1 for TunnellMap.Examples41.targetRoster_41_orbit_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:23:44.709534+00:00
-- url     : https://prove2.me/submissions/3da2457e-f28b-48c5-8b70-a07fceacbee0

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Theorems.hex_77.hex_ac.Thm_TunnellMap_Examples41_targetRosterExec_41
import Theorems.hex_7c.hex_94.Thm_TunnellMap_targetRosterExec_orbit_unique


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution
    (q : (aResidualInvolution 41 (by norm_num)).Orbit) :
    ∃! y : AResidual 41, y ∈ [t1, t2, t3, t4] ∧
      (aResidualInvolution 41 (by norm_num)).orbit y = q := by
  have h := targetRosterExec_orbit_unique (n := 41) (by norm_num) q
  rwa [targetRosterExec_41] at h
end TunnellMap.Examples41
