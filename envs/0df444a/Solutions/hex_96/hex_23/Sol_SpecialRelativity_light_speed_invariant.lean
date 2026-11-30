-- Prove2me | solution 1 for SpecialRelativity.light_speed_invariant
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-30T06:24:46.255206+00:00
-- url     : https://prove2.me/submissions/913c0c9b-9ec8-4b6f-b2d4-832df6b31006

import Mathlib
import Definitions.hex_b6.hex_24.Def_SpecialRelativity

open SpecialRelativity
open Matrix

namespace P2MHole01_a90c6992
theorem solution (u v : Sp) : mink u v = u ⬝ᵥ etaM *ᵥ v := by
  simp [mink, etaM, dotProduct, mulVec, Fin.sum_univ_four, minkDiag]
end P2MHole01_a90c6992

/-- The Minkowski form is the bilinear form of the diagonal matrix `etaM`:
`mink u v = dotProduct u (etaM.mulVec v)`.  Concrete diagonal entries, no
hypothesis needed. -/
-- riskiest
lemma mink_dot (u v : Sp) : mink u v = dotProduct u (etaM.mulVec v) := by
  (first | exact P2MHole01_a90c6992.solution u v | (apply P2MHole01_a90c6992.solution <;> assumption))

namespace P2MHole02_9b3a24e1
theorem solution (M : Matrix (Fin (4 : ℕ)) (Fin (4 : ℕ)) ℝ) (x y : Sp) : M *ᵥ x ⬝ᵥ y = x ⬝ᵥ Mᵀ *ᵥ y := by
  simp [dotProduct, mulVec, vecMul, transpose_apply, Fin.sum_univ_four,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_comm]
  ring
end P2MHole02_9b3a24e1

/-- The transpose slides across the dot product:
`dotProduct (M.mulVec x) y = dotProduct x (Mᵀ.mulVec y)` for a square matrix
`M`.  No hypothesis needed. -/
lemma dot_adjoint (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : Sp) :
    dotProduct (M.mulVec x) y = dotProduct x (Mᵀ.mulVec y) := by
  (first | exact P2MHole02_9b3a24e1.solution M x y | (apply P2MHole02_9b3a24e1.solution <;> assumption))

/-- Milestone: the principle of light speed invariance, in its exact geometric
form.  Lorentz transformations preserve the Minkowski form, hence preserve its
null cone: every separation class `Δs² = 0` — the class of separations
realizable by light signals — is carried to a separation of the same class.
"The speed of light in vacuum is the same for all observers, regardless of the
motion of light source or observer." -/
theorem solution (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsLorentz A)
    (u : Sp) (hu : IsNull u) : IsNull (A.mulVec u) := by
  unfold IsNull at *
  rw [mink_dot]
  rw [dot_adjoint]
  rw [Matrix.mulVec_mulVec (A.mulVec u) Aᵀ etaM]
  rw [Matrix.mulVec_mulVec u (Aᵀ * etaM) A]
  rw [hA]
  rw [← mink_dot]
  exact hu
