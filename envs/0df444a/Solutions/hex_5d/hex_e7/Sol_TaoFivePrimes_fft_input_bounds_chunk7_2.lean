-- Prove2me | solution 2 for TaoFivePrimes.fft_input_bounds_chunk7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.74779+00:00
-- url     : https://prove2.me/submissions/ee8f2cd1-3796-4306-b814-29ede288f37d

import Definitions.hex_17.hex_bb.Def_TaoFivePrimes_RHHighFFTInputR23
import Definitions.hex_8e.hex_95.Def_TaoFivePrimes_RHHighFFTInputI23
import Definitions.hex_43.hex_ee.Def_TaoFivePrimes_RHHighFFTInputR24
import Definitions.hex_bf.hex_89.Def_TaoFivePrimes_RHHighFFTInputI24
import Definitions.hex_d0.hex_ed.Def_TaoFivePrimes_RHHighFFTInputR25
import Definitions.hex_4f.hex_5d.Def_TaoFivePrimes_RHHighFFTInputI25
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows ∈ [RHHighFFTInputR23.rows,RHHighFFTInputI23.rows,RHHighFFTInputR24.rows,RHHighFFTInputI24.rows,RHHighFFTInputR25.rows,RHHighFFTInputI25.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
