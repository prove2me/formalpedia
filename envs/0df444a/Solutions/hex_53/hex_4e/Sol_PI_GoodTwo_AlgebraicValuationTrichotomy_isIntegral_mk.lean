-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.isIntegral_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:55:43.511904+00:00
-- url     : https://prove2.me/submissions/6ef06667-a1f5-4bce-9869-34d7006da594

import Mathlib
import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Theorems.hex_8f.hex_79.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_isIntegral_omega

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
theorem _root_.solution (x y : ℤ) : IsIntegral ℤ (⟨x, y⟩ : Kq m) := by
  have hint : ∀ n : ℤ, IsIntegral ℤ (n : Kq m) := fun n => by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ (Kq m) n))
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, map_intCast, map_intCast]
  exact (hint x).add ((hint y).mul (isIntegral_omega m))
end PI.GoodTwo.AlgebraicValuationTrichotomy
