-- Prove2me | solution 1 for CompositionAlgebra.CD.nf_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:02.637908+00:00
-- url     : https://prove2.me/submissions/ae25fc4f-3116-4e0d-bf79-4f7a677cd54a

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
theorem _root_.solution (x : CD D) : nf x = nf x.fst + nf x.snd := rfl
end CD
end CompositionAlgebra
