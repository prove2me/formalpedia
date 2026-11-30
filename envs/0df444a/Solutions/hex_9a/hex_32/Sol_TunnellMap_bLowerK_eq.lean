-- Prove2me | solution 1 for TunnellMap.bLowerK_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:53:36.726982+00:00
-- url     : https://prove2.me/submissions/3579082a-0cc5-44a6-8dff-d4c486829ad6

import Definitions.hex_74.hex_69.Def_TunnellMap_KernelArith
import Definitions.hex_26.hex_ba.Def_TunnellMap_BlockGeneratorCorrect
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Theorems.hex_19.hex_09.Thm_TunnellMap_ceil_intCast_div_intCast
import Theorems.hex_3b.hex_f9.Thm_TunnellMap_isqrtK_eq
attribute [local simp] TunnellMap.isqrtK_eq



set_option autoImplicit true
open TunnellMap
open OrderedGenerator
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hn : 0 ≤ n) {p : Triple} (F : OrthogonalFrame p)
    (A q : ℤ) : bLowerK n F A q = bLower n F A q := by
  rw [bLowerK, bLower, ceil_intCast_div_intCast _ _ hn, isqrtK_eq]
end TunnellMap
