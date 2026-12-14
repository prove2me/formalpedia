-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.left_prefix_002_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:48:02.414124+00:00
-- url     : https://prove2.me/submissions/a2844869-568d-488e-8bff-8a0aa2434912

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_02.hex_e7.Def_D1Bound5_SmallPairLightData19LeftCached_Definitions
import Definitions.hex_c9.hex_d5.Def_D1Bound5_SmallPairLightData19LeftRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 198
      (PairLightPrepared19.leftCached.drop 248) (PairLightPrepared19.leftRows.drop 248) = true := by
  first | rfl | decide
