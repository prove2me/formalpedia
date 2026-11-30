-- Prove2me | solution 1 for NRR.IsPrimeEquivariant.preimage_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:37:53.229865+00:00
-- url     : https://prove2.me/submissions/556668c2-8f09-40a0-b9e1-872aee877fb1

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
    [MulAction (PrimeSymmetry hp) Y]
    {f : X → Y} {T : Set Y}
    (hf : IsPrimeEquivariant (hp := hp) f)
    (hT : IsPrimeInvariant (hp := hp) T) :
    IsPrimeInvariant (hp := hp) (f ⁻¹' T) := by
  intro g x hx
  change f (g • x) ∈ T
  rw [hf g x]
  exact hT g (f x) hx
end IsPrimeEquivariant
end NRR
