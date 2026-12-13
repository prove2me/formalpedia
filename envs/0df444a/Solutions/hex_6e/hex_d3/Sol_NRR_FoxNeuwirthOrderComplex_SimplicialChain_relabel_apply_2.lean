-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.066014+00:00
-- url     : https://prove2.me/submissions/aeb3a23d-9d5b-4697-8c4b-477fc65e9021

import Mathlib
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
theorem solution
    (sigma : Equiv.Perm (Fin p))
    (chain : SimplicialChain R p d) (s : Simplex p d) :
    relabel sigma chain s = chain (s.relabel sigma.symm) := by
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
  | (try unfold relabel; try unfold sigma; try unfold chain; first | rfl | simp_all | ring | omega | grind | aesop)
