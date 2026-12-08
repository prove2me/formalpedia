-- Prove2me | solution 2 for SelectedProfileCertificate.row_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:41:28.834116+00:00
-- url     : https://prove2.me/submissions/530f0522-6458-454f-b7bf-0ed53d3fc801

import Definitions.hex_d5.hex_fc.Def_AnalyticEnclosures
import Definitions.hex_3d.hex_d6.Def_SelectedProfileCertificate
set_option autoImplicit true
open SelectedProfileCertificate
open AnalyticEnclosures
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : rows.length = 27 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
