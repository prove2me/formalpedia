-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds03
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.464196+00:00
-- url     : https://prove2.me/submissions/f7b64114-aae0-4049-a073-ea7d09a28596

import Mathlib
import Definitions.hex_b5.hex_6c.Def_TaoFivePrimes_RHBatch01FFTInputR03
import Definitions.hex_52.hex_00.Def_TaoFivePrimes_RHBatch01FFTInputI03
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHBatch01FFTInputR03.rows,RHBatch01FFTInputI03.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
