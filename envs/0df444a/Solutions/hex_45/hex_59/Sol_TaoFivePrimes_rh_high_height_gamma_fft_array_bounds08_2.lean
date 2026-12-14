-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds08
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.122857+00:00
-- url     : https://prove2.me/submissions/9eb06a40-c3fd-49f3-8710-f0353b9f1fe0

import Mathlib
import Definitions.hex_8d.hex_03.Def_TaoFivePrimes_RHHighFFTInputR08
import Definitions.hex_01.hex_84.Def_TaoFivePrimes_RHHighFFTInputI08
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR08.rows,RHHighFFTInputI08.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
