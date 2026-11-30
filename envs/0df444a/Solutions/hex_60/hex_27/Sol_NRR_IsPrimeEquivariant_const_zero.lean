-- Prove2me | solution 1 for NRR.IsPrimeEquivariant.const_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:37:38.062143+00:00
-- url     : https://prove2.me/submissions/942c8c54-5dee-42f3-8747-ca08ece23fac

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap

set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}
namespace NRR
namespace IsPrimeEquivariant
theorem _root_.solution
    [MulAction (PrimeSymmetry hp) X]
    [Zero Y] [MulAction (PrimeSymmetry hp) Y]
    (hzero : ∀ g : PrimeSymmetry hp, g • (0 : Y) = 0) :
    IsPrimeEquivariant (hp := hp) (fun _ : X => (0 : Y)) := by
  intro g x
  exact (hzero g).symm
end IsPrimeEquivariant
end NRR
