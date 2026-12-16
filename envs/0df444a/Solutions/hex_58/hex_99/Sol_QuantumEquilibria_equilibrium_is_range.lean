-- Prove2me | solution 1 for QuantumEquilibria.equilibrium_is_range
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:21:36.449127+00:00
-- url     : https://prove2.me/submissions/36155767-5b07-4e2b-82ea-876600a1f8c0

import Mathlib
import Definitions.hex_ca.hex_89.Def_QuantumEquilibria_Defs
namespace QuantumEquilibria
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : H →L[ℝ] H) (hP : IsStarProjection P) (v : H) :
    Equilibrium P v ↔ ∃ w, P w = v := by
  constructor
  · intro h; exact ⟨v, h⟩
  · rintro ⟨w, rfl⟩
    have := hP.isIdempotentElem.eq
    show P (P w) = P w
    exact congrArg (fun f : H →L[ℝ] H => f w) this
end QuantumEquilibria
