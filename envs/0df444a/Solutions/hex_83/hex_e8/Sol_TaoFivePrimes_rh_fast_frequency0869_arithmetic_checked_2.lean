-- Prove2me | solution 2 for TaoFivePrimes.rh_fast_frequency0869_arithmetic_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.999022+00:00
-- url     : https://prove2.me/submissions/db4fe812-2069-4ef5-8d81-239591cd129e

import Definitions.hex_3c.hex_11.Def_TaoFivePrimes_RHFastWindowFrequency0869
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : RHFastBallFrequencyChecker.valid 869
 RHFastWindowFrequency0869.anchor RHFastWindowFrequency0869.pi RHFastWindowFrequency0869.root RHFastWindowFrequency0869.omega RHFastWindowFrequency0869.qs RHFastWindowFrequency0869.factors RHFastWindowFrequency0869.hs RHFastWindowFrequency0869.es RHFastWindowFrequency0869.ss RHFastWindowFrequency0869.reference=true := by
  first | rfl | decide
