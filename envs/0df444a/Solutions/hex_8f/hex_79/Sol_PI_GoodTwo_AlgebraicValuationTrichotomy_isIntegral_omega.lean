-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.isIntegral_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:48.955805+00:00
-- url     : https://prove2.me/submissions/1557aea5-0b58-4661-b734-475e917e3446

import Mathlib
import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral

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
theorem _root_.solution : IsIntegral ℤ (ω : Kq m) := by
  refine ⟨Polynomial.X ^ 2 + (Polynomial.C (m : ℤ) - Polynomial.X), Polynomial.monic_X_pow_add ?_, ?_⟩
  · exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (by compute_degree!)) (by norm_num)
  · simp [QuadraticAlgebra.ext_iff, sq]
end PI.GoodTwo.AlgebraicValuationTrichotomy
