-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.cycle_of_rankTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:53:57.027861+00:00
-- url     : https://prove2.me/submissions/100a9061-1239-459d-8ae8-3265f5503e1e

import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Theorems.hex_bc.hex_d6.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_terminalMultiplicityTheorem
import Theorems.hex_da.hex_bb.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_cycle_of_rankTwo_and_terminal


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
theorem _root_.solution
    (hrank : RankTwoCancellationTheorem) :
    ∀ {p : Nat} (hp : Nat.Prime p), boundary hp = 0 :=
  cycle_of_rankTwo_and_terminal hrank terminalMultiplicityTheorem
end NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
