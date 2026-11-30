-- Prove2me | solution 1 for TunnellMap.reduceFrame_same_lattice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:24:20.089571+00:00
-- url     : https://prove2.me/submissions/4e1a7cbf-1390-4194-af78-f7d707be556a

import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_81.hex_3e.Def_TunnellMap_ReducedBasisBound
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Theorems.hex_8f.hex_bc.Thm_TunnellMap_frame_same_lattice


set_option autoImplicit true
open TunnellMap
open OrderedGenerator
variable {p : Triple}
namespace TunnellMap
theorem _root_.solution (F : OrthogonalFrame p) (r : Triple) :
    (∃ a b : ℤ, r = span2 a b F.e₁ F.e₂) ↔
      (∃ a b : ℤ, r = span2 a b (reduceFrame F).e₁ (reduceFrame F).e₂) :=
  frame_same_lattice F (reduceFrame F) r
end TunnellMap
