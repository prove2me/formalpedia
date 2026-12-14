-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.011754+00:00
-- url     : https://prove2.me/submissions/64684047-047f-4291-ac4e-5e09e6fb91ff

import Mathlib
import Definitions.hex_2c.hex_cc.Def_TaoFivePrimes_RHHighFFTInputR10
import Definitions.hex_f4.hex_c8.Def_TaoFivePrimes_RHHighFFTInputI10
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR10.rows,RHHighFFTInputI10.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
