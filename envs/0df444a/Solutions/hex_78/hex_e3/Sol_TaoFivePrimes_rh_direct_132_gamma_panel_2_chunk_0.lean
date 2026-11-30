-- Prove2me | solution 1 for TaoFivePrimes.rh_direct_132_gamma_panel_2_chunk_0
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:12:43.785832+00:00
-- url     : https://prove2.me/submissions/5d1842cf-c7f1-4e15-b81e-f6d045956af4

import Definitions.hex_26.hex_05.Def_TaoFivePrimes_RHDirect132Integer
import Definitions.hex_b9.hex_08.Def_TaoFivePrimes_RHDirect132GammaData0
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem solution : ∀ m : Fin 20,
    (RHDirect132Integer.gammaRe 2 (0+m.val),
      RHDirect132Integer.gammaIm 2 (0+m.val)) =
      ((TaoFivePrimes_RHDirect132GammaData0.getD 2 []).getD (0+m.val) (0,0)) := by
  decide +kernel
