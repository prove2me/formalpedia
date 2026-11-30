-- Prove2me | solution 1 for PI.SzEatI.W.card_topsBC_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:46:01.277141+00:00
-- url     : https://prove2.me/submissions/4391fc47-8629-4ec6-b221-7209f75d4fe4

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound
import Theorems.hex_6f.hex_b7.Thm_PI_SzEatI_W_card_kindBC_le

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
theorem _root_.solution (p : ℕ) : ((topsBC D p).card : ℝ) ≤ (D.R.f : ℝ) := by
  have h : (topsBC D p).card ≤ (kindBC D p).card := by
    classical
    convert Finset.card_filter_le (kindBC D p) (fun z => IsTopPl D z)
    unfold Formalism.BasicNotions.topsBC
    congr
  have h' : ((topsBC D p).card : ℝ) ≤ ((kindBC D p).card : ℝ) := by exact_mod_cast h
  exact h'.trans (card_kindBC_le p)
end PI.SzEatI.W
