-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.extensionCancellation_of_internal_terminal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:31:15.276772+00:00
-- url     : https://prove2.me/submissions/08c4d8b1-8221-4274-8eb7-08be364e1ca3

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
    (hp : Nat.Prime p)
    (hint : InternalExtensionCancellation hp)
    (hterminal : TerminalExtensionCancellation hp) :
    ∀ (target : Simplex p (p - 2)) (k : Fin ((p - 2) + 2)),
      extensionCoefficient hp target k = 0 := by
  intro target k
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hk : k.1 < p - 1
  · exact hint target k hk
  · apply hterminal target k
    omega
end NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain
