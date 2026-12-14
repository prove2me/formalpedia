-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds02
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.47511+00:00
-- url     : https://prove2.me/submissions/ba154d5b-369a-43e1-9aca-1ee059a93248

import Mathlib
import Definitions.hex_43.hex_62.Def_TaoFivePrimes_RHBatch01FFTInputR02
import Definitions.hex_9e.hex_da.Def_TaoFivePrimes_RHBatch01FFTInputI02
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHBatch01FFTInputR02.rows,RHBatch01FFTInputI02.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
