-- Prove2me | solution 1 for PI.SzEatI.W.card_kindBC_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:21.880972+00:00
-- url     : https://prove2.me/submissions/f68d5a41-9cff-4799-985f-70c0cd5ffef9

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound
import Theorems.hex_1e.hex_72.Thm_PI_SzEatI_W_card_univ_eq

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
theorem _root_.solution (p : ℕ) : ((kindBC D p).card : ℝ) ≤ (D.R.f : ℝ) := by
  have h : (kindBC D p).card ≤ Fintype.card (Bool × HH D) := by
    exact (Finset.card_filter_le _ _).trans Finset.card_univ.le
  calc ((kindBC D p).card : ℝ) ≤ (Fintype.card (Bool × HH D) : ℝ) := by exact_mod_cast h
    _ = (D.R.f : ℝ) := card_univ_eq
end PI.SzEatI.W
