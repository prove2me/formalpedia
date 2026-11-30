-- Prove2me | solution 1 for TaoFivePrimes.rh_direct_132_gamma_panel_8_chunk_2
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:16:19.325672+00:00
-- url     : https://prove2.me/submissions/15628d01-a90a-411b-9031-867302e3e33e

import Definitions.hex_26.hex_05.Def_TaoFivePrimes_RHDirect132Integer
import Definitions.hex_9d.hex_64.Def_TaoFivePrimes_RHDirect132GammaData2
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem solution : ∀ m : Fin 20,
    (RHDirect132Integer.gammaRe 8 (40+m.val),
      RHDirect132Integer.gammaIm 8 (40+m.val)) =
      ((TaoFivePrimes_RHDirect132GammaData2.getD 0 []).getD (40+m.val) (0,0)) := by
  decide +kernel
