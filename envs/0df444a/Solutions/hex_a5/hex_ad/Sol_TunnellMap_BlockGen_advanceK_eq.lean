-- Prove2me | solution 1 for TunnellMap.BlockGen.advanceK_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:06:33.132973+00:00
-- url     : https://prove2.me/submissions/4af003b6-cc0f-4222-a909-f92f397691fa

import Definitions.hex_74.hex_69.Def_TunnellMap_KernelArith
import Definitions.hex_26.hex_ba.Def_TunnellMap_BlockGeneratorCorrect
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Theorems.hex_d2.hex_19.Thm_TunnellMap_BlockGen_advanceKAux_eq

set_option autoImplicit true
open TunnellMap
open OrderedGenerator
open TunnellMap.BlockGen
variable {n : ℤ} {p : Triple}
variable {s : BResidual n}
namespace TunnellMap.BlockGen
theorem _root_.solution (hn : 0 ≤ n)
    (F : OrthogonalFrame (tau (residualSourceLift s))) (st : GenState)
    (h1 : 1 ≤ st.nextBlock) : advanceK s F st = advance s F st :=
  advanceKAux_eq hn F _ st h1 le_rfl
end TunnellMap.BlockGen
