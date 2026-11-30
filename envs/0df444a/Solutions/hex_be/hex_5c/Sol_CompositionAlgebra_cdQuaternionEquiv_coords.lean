-- Prove2me | solution 1 for CompositionAlgebra.cdQuaternionEquiv_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:43:37.363361+00:00
-- url     : https://prove2.me/submissions/87aad8c5-6d60-4bd4-9d71-daf456fcebb1

import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances
import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms

set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
open scoped Quaternion
open CompositionAlgebra
namespace CompositionAlgebra
theorem _root_.solution (x : CD ℍ[ℝ]) :
    (cdQuaternionEquiv x).coords = ![x.fst.re, x.fst.imI, x.fst.imJ, x.snd.re,
      x.fst.imK, x.snd.imJ, -x.snd.imK, x.snd.imI] := rfl
end CompositionAlgebra
