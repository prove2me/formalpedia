-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds00
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.382764+00:00
-- url     : https://prove2.me/submissions/05745bad-8892-402e-aeff-2160c0b684b8

import Mathlib
import Definitions.hex_40.hex_b0.Def_TaoFivePrimes_RHHighFFTInputR00
import Definitions.hex_8f.hex_a5.Def_TaoFivePrimes_RHHighFFTInputI00
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR00.rows,RHHighFFTInputI00.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
