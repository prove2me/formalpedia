-- Prove2me | solution 2 for GeneralCK.Certificates.E8TAxisProd0001EndpointWitnesses.endpointLogTwo_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:00:38.460128+00:00
-- url     : https://prove2.me/submissions/c317a0ed-8609-4861-aaf0-a213ae25b3d6

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_9c.hex_67.Def_GeneralCK_E8_Prod0001_inputs
import Definitions.hex_d4.hex_4d.Def_GeneralCK_E8_interval_checkers
import Definitions.hex_7f.hex_4f.Def_GeneralCK_E8_semantic_core
import Definitions.hex_16.hex_5f.Def_GeneralCK_E8_Prod0001_endpoint_data

open GeneralCK GeneralCK.Certificates
open Set DyadicInterval E8TAxisStableInterval E8TAxisStableScalar
open E8TAxisFirstCellInverseCoverage E8TAxisProd0001Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open GeneralCK.Certificates.E8TAxisProd0001EndpointWitnesses
theorem solution :
    logBoxCheck (ofInt precision 2) endpointLogTwo fastLogWitness = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
