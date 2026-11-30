-- Prove2me | solution 1 for PI.SzEatI.W.gam_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:58.1989+00:00
-- url     : https://prove2.me/submissions/9b29b6a4-d2a4-4059-98a7-1f89e82dfd73

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7}
namespace PI.SzEatI.W
theorem _root_.solution (p : ℕ) (hp : 2 ≤ p) : 0 ≤ gam p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold Formalism.MainNotions.G.gam
  apply div_nonneg (by linarith)
  nlinarith
end PI.SzEatI.W
