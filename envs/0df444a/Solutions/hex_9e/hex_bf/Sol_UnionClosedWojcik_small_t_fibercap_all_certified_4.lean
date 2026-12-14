-- Prove2me | solution 4 for UnionClosedWojcik.small_t_fibercap_all_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:26.936078+00:00
-- url     : https://prove2.me/submissions/c6c02236-30a2-4f55-a4a6-dd3ea176998a

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    smallTWitnesses.all (fun x => checkTDWitness x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true := by
  first | rfl | decide
