-- Prove2me | solution 1 for UnionClosedWojcik.small_t_fibercap_all_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:12:43.869396+00:00
-- url     : https://prove2.me/submissions/de3b3766-bb48-4a8b-a66d-14ab4573f0d4

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik in
theorem solution :
    smallTWitnesses.all (fun x => checkTDWitness x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true := by
  decide
