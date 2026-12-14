-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.142947+00:00
-- url     : https://prove2.me/submissions/58430364-e221-4fc5-9b5a-cf4e32adf248

import Mathlib
import Definitions.hex_7f.hex_72.Def_TaoFivePrimes_RHHighFFTInputR04
import Definitions.hex_ef.hex_61.Def_TaoFivePrimes_RHHighFFTInputI04
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR04.rows,RHHighFFTInputI04.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
