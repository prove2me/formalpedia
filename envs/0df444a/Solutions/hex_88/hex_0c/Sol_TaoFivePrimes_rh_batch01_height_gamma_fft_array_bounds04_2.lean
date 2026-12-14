-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.367114+00:00
-- url     : https://prove2.me/submissions/38e1a3dc-ea32-4740-9cc4-d58898b7f7f1

import Mathlib
import Definitions.hex_fb.hex_0d.Def_TaoFivePrimes_RHBatch01FFTInputR04
import Definitions.hex_dc.hex_7a.Def_TaoFivePrimes_RHBatch01FFTInputI04
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHBatch01FFTInputR04.rows,RHBatch01FFTInputI04.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
