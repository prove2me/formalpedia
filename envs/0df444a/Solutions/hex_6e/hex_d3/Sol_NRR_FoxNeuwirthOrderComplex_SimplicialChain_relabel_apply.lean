-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:30:38.243581+00:00
-- url     : https://prove2.me/submissions/218bd84d-b7a1-464f-b821-bfe1e82b545c

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.SimplicialChain
noncomputable section
variable {R : Type*} [CommRing R]
namespace NRR.FoxNeuwirthOrderComplex.SimplicialChain
theorem _root_.solution
    (sigma : Equiv.Perm (Fin p))
    (chain : SimplicialChain R p d) (s : Simplex p d) :
    relabel sigma chain s = chain (s.relabel sigma.symm) :=
  rfl
end NRR.FoxNeuwirthOrderComplex.SimplicialChain
