-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.topChain_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:30:58.037133+00:00
-- url     : https://prove2.me/submissions/bffaaa69-5817-4515-a890-577b0fb21bf0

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
namespace NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain
theorem _root_.solution
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    topChain hp s = (affineBlockDeterminant hp s : ZMod p) :=
  rfl
end NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain
