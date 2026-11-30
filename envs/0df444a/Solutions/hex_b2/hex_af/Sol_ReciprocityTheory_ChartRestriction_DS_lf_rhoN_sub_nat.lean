-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_rhoN_sub_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:46.208934+00:00
-- url     : https://prove2.me/submissions/dddddec9-01ed-4999-a0c0-3a46da48183d

import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_ab.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylPos
import Definitions.hex_46.hex_66.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CarSumSqZeroOfAnti
import Definitions.hex_2a.hex_37.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockD
import Theorems.hex_43.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_lfD_cnt
import Theorems.hex_f5.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_lfD_single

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
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) {a b : Fin n} (hab : a < b) (he : ε a = ε b) :
    ∃ m : ℕ, rhoN ε a - rhoN ε b = m := by
  refine ⟨(univ.filter fun c => a < c ∧ c < b ∧ ε c ≠ ε a).card, ?_⟩
  have hc := lfD_cnt (fun c => ε c ≠ ε a) hab
  rw [lfD_single, lfD_single, if_neg (fun h => h rfl), if_neg (fun h => h he.symm)] at hc
  have hr := congrArg (Nat.cast : ℕ → ℝ) hc
  push_cast at hr
  simp only [rhoN, ← he]
  linarith
end ReciprocityTheory.ChartRestriction.DS
