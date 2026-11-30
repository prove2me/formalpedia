-- Prove2me | solution 1 for NRR.FoxNeuwirth.prime_dvd_unsignedFacetCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:21:43.338428+00:00
-- url     : https://prove2.me/submissions/c28339f7-c7ba-43fc-9149-8fc510db16c1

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
    (p : ℤ) ∣ unsignedFacetCoefficient p k := by
  exact Nat.cast_dvd_cast (prime_dvd_shuffleMultiplicity hp hk0 hkp)
end NRR.FoxNeuwirth
