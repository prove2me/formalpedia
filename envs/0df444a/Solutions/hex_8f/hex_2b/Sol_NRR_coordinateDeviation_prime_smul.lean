-- Prove2me | solution 1 for NRR.coordinateDeviation_prime_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:02.546021+00:00
-- url     : https://prove2.me/submissions/40d10224-7bb0-4398-bb32-0295c4bd094c

import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Theorems.hex_9d.hex_d3.Thm_NRR_coordinateDeviation_relabel


set_option autoImplicit true
open NRR
variable {p : ℕ}
namespace NRR
theorem _root_.solution
    (hp : Nat.Prime p) (v : Fin p → ℝ) (g : PrimeSymmetry hp) :
    coordinateDeviation hp.pos (g • v) = g • coordinateDeviation hp.pos v :=
  coordinateDeviation_relabel hp.pos (PrimeSymmetry.toPerm hp g) v
end NRR
