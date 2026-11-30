-- Prove2me | solution 1 for NRR.AAK.simplestRoute_topFlagSubdivision_defined
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:45:15.282044+00:00
-- url     : https://prove2.me/submissions/02041804-601c-4534-835c-e85cb6278b95

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.AAK
namespace NRR.AAK
theorem _root_.solution :
    Nonempty (FoxNeuwirthOrderComplex.SimplicialChain (ZMod 2) 2 1) :=
  ⟨FoxNeuwirthOrderComplex.TopFlagSubdivision.chain⟩
end NRR.AAK
