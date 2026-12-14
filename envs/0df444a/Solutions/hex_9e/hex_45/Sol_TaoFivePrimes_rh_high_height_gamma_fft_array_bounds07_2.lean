-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds07
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.234978+00:00
-- url     : https://prove2.me/submissions/e401c04d-cb72-49c0-87c9-678723c789ed

import Mathlib
import Definitions.hex_6f.hex_37.Def_TaoFivePrimes_RHHighFFTInputR07
import Definitions.hex_ab.hex_35.Def_TaoFivePrimes_RHHighFFTInputI07
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR07.rows,RHHighFFTInputI07.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
