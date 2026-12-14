-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_new256_compact_block61
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:34.560153+00:00
-- url     : https://prove2.me/submissions/b149f24b-33a0-429e-a04f-618220c9c0a3

import Definitions.hex_7c.hex_d5.Def_TaoFivePrimes_RHBatch01New256CompactReference
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : RHBatch01New256CompactReference.block 1952 2=true := by
  first | rfl | decide
