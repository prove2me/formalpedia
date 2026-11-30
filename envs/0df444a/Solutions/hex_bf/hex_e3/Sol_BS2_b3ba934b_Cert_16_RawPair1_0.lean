-- Prove2me | solution 1 for BS2_b3ba934b_Cert_16_RawPair1_0
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T20:31:35.17043+00:00
-- url     : https://prove2.me/submissions/d0bbfa88-4a04-455e-9d07-c84dfa7a6b3b

import Definitions.hex_6c.hex_2b.Def_BS2_b3ba934b_Endpoint16NumericData
import Definitions.hex_fa.hex_03.Def_BS2_b3ba934b_Endpoint16RawData
import Definitions.hex_b0.hex_d5.Def_BS2_b3ba934b_Endpoint16RawPair1_0
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
open ThreeBoundNumeric ThreeBoundFullProfile
open ThreeBoundMinmaxNumeric ThreeBoundMinmaxNumeric.Endpoint16

theorem solution : (ThreeBoundMinmaxA.rawAExpr 16 caps records
    (recipe 1 0) (recipe 1 2)).eval profile1≤11659749300103673188588500000000000000000000000000000000000000000000000 := by
  exact ThreeBoundMinmaxNumeric.Endpoint16.RawPair1_0.raw_bound
