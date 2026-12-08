-- Prove2me | solution 3 for NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:31.788542+00:00
-- url     : https://prove2.me/submissions/d0873ce2-5aa9-40a2-aa75-1f11b8bf3b9c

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold relabel; try unfold chain; first | rfl | simp_all | ring | omega | grind | aesop)
