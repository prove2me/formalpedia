-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.566593+00:00
-- url     : https://prove2.me/submissions/3d01f118-ba38-42ce-804f-0376de158ecc

import Mathlib
import Definitions.hex_2d.hex_67.Def_TaoFivePrimes_RHBatch01FFTInputR01
import Definitions.hex_7c.hex_b8.Def_TaoFivePrimes_RHBatch01FFTInputI01
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHBatch01FFTInputR01.rows,RHBatch01FFTInputI01.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
