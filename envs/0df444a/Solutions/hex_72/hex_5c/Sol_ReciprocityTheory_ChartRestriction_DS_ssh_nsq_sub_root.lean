-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ssh_nsq_sub_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:32:33.020938+00:00
-- url     : https://prove2.me/submissions/caf8ec5c-96e7-4dc6-ad91-fb53204d0227

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Theorems.hex_a7.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_dot_root_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (lam : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    nsq (lam - root a b) = nsq lam - 2 * (lam a - lam b) + 2 := by
  have e : nsq (lam - root a b) = nsq lam - 2 * dot (root a b) lam + dot (root a b) (root a b) := by
    unfold nsq dot
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [e, dot_root_left, dot_root_left]
  have ha : root a b a = 1 := by simp [root, hab]
  have hb : root a b b = -1 := by simp [root, Ne.symm hab]
  rw [ha, hb]
  ring
end ReciprocityTheory.ChartRestriction.DS
