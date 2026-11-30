-- Prove2me | solution 1 for NRR.FoxNeuwirth.primeTopIncidenceData_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:41:54.732534+00:00
-- url     : https://prove2.me/submissions/bcba3cc9-bf46-47d0-a2bf-6e24fcc361bf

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
    (hp : Nat.Prime p) :
    topIncidenceBoundary (primeTopIncidenceData hp).topChain = 0 :=
  (primeTopIncidenceData hp).boundary_zero
end NRR.FoxNeuwirth
