-- Prove2me | solution 1 for CompositionAlgebra.CD.ip_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:03.506833+00:00
-- url     : https://prove2.me/submissions/b86883d7-c7c8-45c5-9076-710e3b40d6ad

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson

set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
universe u
variable {D : Type u} [Ring D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D]
namespace CompositionAlgebra
namespace CD
theorem _root_.solution (x y : CD D) : ip x y = ip x.fst y.fst + ip x.snd y.snd := rfl
end CD
end CompositionAlgebra
