-- Prove2me | solution 1 for NRR.FoxNeuwirth.topIncidenceBoundary_orientedTopChain_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:41:53.731598+00:00
-- url     : https://prove2.me/submissions/c3a20fbc-6881-4fe3-a8ba-27f57be91f14

import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
variable {p : Nat}
variable {R : Type*} [CommRing R]
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (a : BarredPermutation p) :
    topIncidenceBoundary (orientedTopChain hp) a =
      actualTopBoundaryCoefficient a :=
  rfl
end NRR.FoxNeuwirth
