-- Prove2me | solution 1 for NRR.coordinateMean_prime_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:22:40.409123+00:00
-- url     : https://prove2.me/submissions/d13bb3c5-97a7-4f1a-9d26-bb04074cb6a4

import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Theorems.hex_bf.hex_67.Thm_NRR_coordinateMean_relabel


set_option autoImplicit true
open NRR
variable {p : ℕ}
namespace NRR
theorem _root_.solution
    (hp : Nat.Prime p) (v : Fin p → ℝ) (g : PrimeSymmetry hp) :
    coordinateMean hp.pos (g • v) = coordinateMean hp.pos v :=
  coordinateMean_relabel hp.pos (PrimeSymmetry.toPerm hp g) v
end NRR
