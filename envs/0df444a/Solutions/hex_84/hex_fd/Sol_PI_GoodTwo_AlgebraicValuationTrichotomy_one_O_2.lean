-- Prove2me | solution 2 for PI.GoodTwo.AlgebraicValuationTrichotomy.one_O
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:54.606485+00:00
-- url     : https://prove2.me/submissions/6b4e87f4-52e5-4c55-b218-25eddcc6494c

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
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
theorem solution : (1 : 𝓞 (Kq m)) = mkO m 1 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
