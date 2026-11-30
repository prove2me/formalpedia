-- Prove2me | solution 1 for NRR.FoxNeuwirth.shuffleMultiplicity_mod_prime_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:35:26.083188+00:00
-- url     : https://prove2.me/submissions/4b04a642-13d7-437d-8595-2bb403e54442

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
import Theorems.hex_37.hex_0c.Thm_NRR_FoxNeuwirth_prime_dvd_shuffleMultiplicity

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
variable {p k : ℕ}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) :
    shuffleMultiplicity p k % p = 0 := by
  exact Nat.mod_eq_zero_of_dvd (prime_dvd_shuffleMultiplicity hp hk0 hkp)
end NRR.FoxNeuwirth
