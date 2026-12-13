-- Prove2me | solution 2 for NRR.FoxNeuwirth.zeroFacetBoundary_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.647424+00:00
-- url     : https://prove2.me/submissions/8a689ad1-e35b-4150-994f-fa4d39748eb3

import Mathlib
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
theorem solution
    (chain : FacetChain p R) (u : PUnit) :
    zeroFacetBoundary chain u = 0 := by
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
  | (try unfold zeroFacetBoundary; try unfold chain; first | rfl | simp_all | ring | omega | grind | aesop)
