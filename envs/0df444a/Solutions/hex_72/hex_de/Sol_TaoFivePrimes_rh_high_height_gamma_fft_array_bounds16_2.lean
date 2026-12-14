-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.822613+00:00
-- url     : https://prove2.me/submissions/612e92d1-0c56-492c-90fd-4d2b2ec30b3e

import Mathlib
import Definitions.hex_9a.hex_17.Def_TaoFivePrimes_RHHighFFTInputR16
import Definitions.hex_05.hex_88.Def_TaoFivePrimes_RHHighFFTInputI16
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR16.rows,RHHighFFTInputI16.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
