-- Prove2me | solution 1 for NRR.IsPrimeEquivariant.id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:01.672597+00:00
-- url     : https://prove2.me/submissions/f395f0ce-bf17-4181-baab-5a827a82e263

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap

set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}
namespace NRR
namespace IsPrimeEquivariant
theorem _root_.solution
    [MulAction (PrimeSymmetry hp) X] :
    IsPrimeEquivariant (hp := hp) (fun x : X => x) := by
  intro g x
  rfl
end IsPrimeEquivariant
end NRR
