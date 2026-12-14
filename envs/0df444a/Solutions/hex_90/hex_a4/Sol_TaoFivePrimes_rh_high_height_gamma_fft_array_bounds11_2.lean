-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.038208+00:00
-- url     : https://prove2.me/submissions/e7464e83-e07b-440a-87b8-168c13b21bc9

import Mathlib
import Definitions.hex_64.hex_ba.Def_TaoFivePrimes_RHHighFFTInputR11
import Definitions.hex_2a.hex_3a.Def_TaoFivePrimes_RHHighFFTInputI11
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR11.rows,RHHighFFTInputI11.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
