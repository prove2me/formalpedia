-- Prove2me | solution 1 for BS2_b3ba934b_Cert_40_RawPair1_28
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T03:46:29.497996+00:00
-- url     : https://prove2.me/submissions/5430192e-4e1e-41a5-87e3-232935dd2d63

import Definitions.hex_d9.hex_f4.Def_BS2_b3ba934b_Endpoint40NumericData
import Definitions.hex_1b.hex_cf.Def_BS2_b3ba934b_Endpoint40RawPair1_28
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
open ThreeBoundNumeric ThreeBoundFullProfile
open ThreeBoundNumeric.Endpoint40

theorem solution : (rawAExpr 40 caps records (recipe 1 3) (recipe 1 9)).eval profile1≤45306527546439468734521540000000000000000000000000000000000000000000000 := by
  exact ThreeBoundNumeric.Endpoint40.RawPair1_28.raw_bound
