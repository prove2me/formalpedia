-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.629037+00:00
-- url     : https://prove2.me/submissions/d900206a-2818-4d19-8bae-fb97f5cffe5c

import Mathlib
import Definitions.hex_76.hex_cb.Def_TaoFivePrimes_RHHighFFTInputR22
import Definitions.hex_8f.hex_dd.Def_TaoFivePrimes_RHHighFFTInputI22
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR22.rows,RHHighFFTInputI22.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
