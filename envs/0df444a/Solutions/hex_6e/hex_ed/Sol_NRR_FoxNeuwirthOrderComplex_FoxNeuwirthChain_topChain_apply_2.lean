-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.topChain_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.742777+00:00
-- url     : https://prove2.me/submissions/6455ea9b-ef76-46f3-bbc5-c90339ea8dc5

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
open NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain
noncomputable section
theorem solution
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    topChain hp s = (affineBlockDeterminant hp s : ZMod p) := by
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
  | (try unfold ZMod; first | rfl | simp_all | ring | omega | grind | aesop)
