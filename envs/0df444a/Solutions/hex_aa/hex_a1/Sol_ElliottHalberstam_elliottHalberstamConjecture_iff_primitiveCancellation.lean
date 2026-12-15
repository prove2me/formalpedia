-- Prove2me | solution 1 for ElliottHalberstam.elliottHalberstamConjecture_iff_primitiveCancellation
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:30:05.865167+00:00
-- url     : https://prove2.me/submissions/783ae3ca-2087-4c1f-8f66-05dfe60f12f9

import Mathlib
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation
import Theorems.hex_af.hex_95.Thm_ElliottHalberstam_ehLevelPsi_iff_ehLevelTheta
import Theorems.hex_2f.hex_c3.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff_theta
import Theorems.hex_a4.hex_b4.Thm_ElliottHalberstam_ehLevelPsi_iff_primitiveCancellation

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The conjecture in the `ψ` form is equivalent to the conjecture in the `ϑ` form. -/
theorem elliottHalberstamConjecturePsi_iff_theta :
    ElliottHalberstamConjecturePsi ↔ ElliottHalberstamConjectureTheta :=
  forall₂_congr fun _ hθ ↦ ehLevelPsi_iff_ehLevelTheta hθ

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- **The `π` form of the Elliott–Halberstam conjecture is equivalent to the `ψ` form.** -/
theorem elliottHalberstamConjecture_iff_psi :
    ElliottHalberstamConjecture ↔ ElliottHalberstamConjecturePsi :=
  elliottHalberstamConjecture_iff_theta.trans elliottHalberstamConjecturePsi_iff_theta.symm

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution :
    ElliottHalberstamConjecture ↔ ∀ θ : ℝ, θ < 1 → PrimitiveCancellation θ := by
  rw [elliottHalberstamConjecture_iff_psi]
  exact ⟨fun h θ hθ ↦ (ehLevelPsi_iff_primitiveCancellation hθ).mp (h θ hθ),
    fun h θ hθ ↦ (ehLevelPsi_iff_primitiveCancellation hθ).mpr (h θ hθ)⟩
