-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.inK_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T12:24:04.539828+00:00
-- url     : https://prove2.me/submissions/d4f826a8-32c4-4ffd-9641-3fb1ff63f0b2

import Definitions.hex_19.hex_13.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OpEqExp
import Definitions.hex_58.hex_87.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelCext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (ε : Fin n → Bool) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inK ε X) (a b : Fin n) :
    (ε a ≠ ε b → X a b = 0) ∧ star (X b a) = - X a b := by
  have h1 := congrFun (congrFun hX.1 a) b
  have h2 := congrFun (congrFun hX.2 a) b
  by_cases ha : ε a <;> by_cases hb : ε b <;>
    simp [Jm, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb] at h1 h2 ⊢
  all_goals first
    | exact ⟨by linear_combination h2 / 2, by linear_combination h1 + h2⟩
    | exact ⟨by linear_combination -h2 / 2, by linear_combination -h1 - h2⟩
    | linear_combination h1 | linear_combination -h1
end ReciprocityTheory.ChartRestriction.DS.HW
