-- Prove2me | solution 1 for PI.SzEatI.W.exp_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:54.886419+00:00
-- url     : https://prove2.me/submissions/47a134d5-5073-48e8-8833-ebefaed82cac

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_7b.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_ExpPowEq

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
namespace PI.SzEatI.W
theorem _root_.solution (y : ℝ) (k : ℕ) : Real.exp y ^ k = Real.exp (k * y) := (Real.exp_nat_mul y k).symm
end PI.SzEatI.W
