-- Prove2me | solution 2 for UnionClosedWojcik.small_t_fibercap_all_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:38:46.936483+00:00
-- url     : https://prove2.me/submissions/135dc1f8-7dba-4ccf-87a4-4ad366197732

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik
theorem solution :
    smallTWitnesses.all (fun x => checkTDWitness x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
