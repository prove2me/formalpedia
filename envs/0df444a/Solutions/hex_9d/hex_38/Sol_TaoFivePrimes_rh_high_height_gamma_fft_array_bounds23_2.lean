-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.699633+00:00
-- url     : https://prove2.me/submissions/eb36261f-0435-4cae-aed2-0ab06cd1a32c

import Mathlib
import Definitions.hex_17.hex_bb.Def_TaoFivePrimes_RHHighFFTInputR23
import Definitions.hex_8e.hex_95.Def_TaoFivePrimes_RHHighFFTInputI23
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR23.rows,RHHighFFTInputI23.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
