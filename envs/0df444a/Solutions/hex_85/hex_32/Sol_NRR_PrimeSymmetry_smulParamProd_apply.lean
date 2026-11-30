-- Prove2me | solution 1 for NRR.PrimeSymmetry.smulParamProd_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:35.214558+00:00
-- url     : https://prove2.me/submissions/737841f6-2c08-4e17-976c-a4b39b8baf6d

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap

set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}
namespace NRR
namespace PrimeSymmetry
theorem _root_.solution
    [MulAction (PrimeSymmetry hp) X]
    (g : PrimeSymmetry hp) (z : P × X) :
    PrimeSymmetry.smulParamProd (hp := hp) g z = (z.1, g • z.2) := rfl
end PrimeSymmetry
end NRR
