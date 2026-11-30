-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ssh_rhoN_consec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:32:33.75414+00:00
-- url     : https://prove2.me/submissions/8c573e8c-0d13-45c2-b68c-3052c7e9d13b

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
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
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) {x y : Fin n} (hxy : x < y) (he : ε x = ε y)
    (hc : ∀ c, x < c → c < y → False) : rhoN ε x = rhoN ε y := by
  have h := lfD_cnt (fun c => ε c ≠ ε x) hxy
  have h1 : (univ.filter fun c => c = x ∧ ε c ≠ ε x).card = 0 := by
    rw [lfD_single]; simp
  have h2 : (univ.filter fun c => c = y ∧ ε c ≠ ε x).card = 0 := by
    rw [lfD_single]; simp [he]
  have h3 : (univ.filter fun c => x < c ∧ c < y ∧ ε c ≠ ε x).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c _ hc'
    exact hc c hc'.1 hc'.2.1
  simp only [rhoN, ← he]
  rw [h1, h2, h3] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at h'
  linarith
end ReciprocityTheory.ChartRestriction.DS
