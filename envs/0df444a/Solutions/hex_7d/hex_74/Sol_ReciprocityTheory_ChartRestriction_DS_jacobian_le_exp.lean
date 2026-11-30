-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.jacobian_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:24:04.028861+00:00
-- url     : https://prove2.me/submissions/4be2799f-b734-4d7b-a303-ae217ecdf413

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_47.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacobianLeExp
import Theorems.hex_83.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_shc_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (z : PCoord ε → ℂ) (f : ℝ → ℝ)
    (hf : ∀ u, shc u ≤ Real.exp (f u)) :
    Jac z ≤ Real.exp (∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b),
      f (pev z a - pev z b)) := by
  unfold Jac
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro a _
    exact Finset.prod_nonneg (fun b _ => le_trans zero_le_one (shc_bounds _).1)
  · intro a _
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro b _
      exact le_trans zero_le_one (shc_bounds _).1
    · intro b _
      exact hf _
end ReciprocityTheory.ChartRestriction.DS
