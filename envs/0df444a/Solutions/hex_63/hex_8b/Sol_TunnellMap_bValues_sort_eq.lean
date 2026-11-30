-- Prove2me | solution 1 for TunnellMap.bValues_sort_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:55:24.635647+00:00
-- url     : https://prove2.me/submissions/a4e65d25-65c8-47cd-b967-c015d4eeb0a5

import Definitions.hex_74.hex_69.Def_TunnellMap_KernelArith
import Definitions.hex_26.hex_ba.Def_TunnellMap_BlockGeneratorCorrect
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Theorems.hex_b3.hex_0f.Thm_TunnellMap_intIcc_sort_eq
import Theorems.hex_9a.hex_32.Thm_TunnellMap_bLowerK_eq
import Theorems.hex_f8.hex_24.Thm_TunnellMap_bUpperK_eq

set_option autoImplicit true
open TunnellMap
open OrderedGenerator
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hn : 0 ≤ n) {p : Triple} (F : OrthogonalFrame p)
    (A q : ℤ) : (bValues n F A q).sort (· ≤ ·) = bValuesL n F A q := by
  rw [bValues, intIcc_sort_eq, bValuesL, bLowerK_eq hn, bUpperK_eq hn]
end TunnellMap
