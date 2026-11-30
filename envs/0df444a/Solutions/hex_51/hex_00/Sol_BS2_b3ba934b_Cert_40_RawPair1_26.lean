-- Prove2me | solution 1 for BS2_b3ba934b_Cert_40_RawPair1_26
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T03:40:02.557014+00:00
-- url     : https://prove2.me/submissions/56032cf3-ef95-4a6c-b775-d8233f5c6553

import Definitions.hex_d9.hex_f4.Def_BS2_b3ba934b_Endpoint40NumericData
import Definitions.hex_f1.hex_ab.Def_BS2_b3ba934b_Endpoint40RawPair1_26
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
open ThreeBoundNumeric ThreeBoundFullProfile
open ThreeBoundNumeric.Endpoint40

theorem solution : (rawAExpr 40 caps records (recipe 1 1) (recipe 1 9)).eval profile1≤37858421375922335576410000000000000000000000000000000000000000000000 := by
  exact ThreeBoundNumeric.Endpoint40.RawPair1_26.raw_bound
