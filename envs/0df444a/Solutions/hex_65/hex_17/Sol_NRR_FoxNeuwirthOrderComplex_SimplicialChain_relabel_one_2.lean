-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:03:28.572733+00:00
-- url     : https://prove2.me/submissions/4ae8f741-452d-47c6-b5d8-b93b4b7228b9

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
theorem solution (chain : SimplicialChain R p d) :
    relabel 1 chain = chain := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
