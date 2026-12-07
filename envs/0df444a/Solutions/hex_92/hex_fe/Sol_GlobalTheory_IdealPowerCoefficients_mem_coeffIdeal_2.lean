-- Prove2me | solution 2 for GlobalTheory.IdealPowerCoefficients.mem_coeffIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:45:22.217665+00:00
-- url     : https://prove2.me/submissions/071bec65-6035-4c51-9859-9ed3f6cace8a

import Mathlib
import Definitions.hex_06.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MemPowIffCoeffMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.IdealPowerCoefficients
open MvPowerSeries Finsupp
variable {R : Type u_1} [CommRing R] {κ : Type u_2}
theorem solution {I : Ideal R} {n : ℕ} {f : MvPowerSeries κ R} :
    f ∈ coeffIdeal I n ↔ ∀ e : κ →₀ ℕ, coeff e f ∈ I ^ (n - e.degree) := by 
  exact Iff.rfl
