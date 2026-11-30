-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fi_convex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:41:31.606048+00:00
-- url     : https://prove2.me/submissions/80bc71b3-ddb2-450f-8616-7109fa3433e1

import Definitions.hex_65.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LseConvexOn
import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
import Theorems.hex_8e.hex_0e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_wS_nonneg__2d5015a1737f
import Theorems.hex_90.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_fi_eq_lse
import Theorems.hex_66.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_lemma3b
import Theorems.hex_ec.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_lse_convexOn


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
theorem _root_.solution {ε : Fin n → Bool} (z : PCoord ε → ℂ) {i : ℕ} (hi : i ≤ n) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Fi ((t : ℂ) • pmat z) i) := by
  have h : (fun t : ℝ => Fi ((t : ℂ) • pmat z) i) =
      fun t : ℝ => Real.log (∑ S, wS z hi S * Real.exp (t * yS z S.1)) := by
    funext t
    exact fi_eq_lse z hi t
  rw [h]
  exact lse_convexOn (wS z hi) (fun S => yS z S.1) (wS_nonneg' z hi) (lemma3b z hi)
end ReciprocityTheory.ChartRestriction.DS
