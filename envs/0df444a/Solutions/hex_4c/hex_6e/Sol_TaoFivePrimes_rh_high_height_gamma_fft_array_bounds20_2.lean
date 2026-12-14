-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.759925+00:00
-- url     : https://prove2.me/submissions/886899a6-c8de-477a-961b-5a687be4e015

import Mathlib
import Definitions.hex_d2.hex_c2.Def_TaoFivePrimes_RHHighFFTInputR20
import Definitions.hex_b2.hex_5c.Def_TaoFivePrimes_RHHighFFTInputI20
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR20.rows,RHHighFFTInputI20.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
