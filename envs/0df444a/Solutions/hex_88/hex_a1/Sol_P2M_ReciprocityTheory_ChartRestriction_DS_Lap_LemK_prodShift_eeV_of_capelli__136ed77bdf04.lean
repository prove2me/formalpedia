-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_prodShift_eeV_of_capelli__136ed77bdf04
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:38.556662+00:00
-- url     : https://prove2.me/submissions/e16422ee-404d-4682-9a0b-3c36721a6dd2

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
import Theorems.hex_4e.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_prodShift_eeV_of_capelli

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
    (E : Fin n → Fin n → Module.End ℂ M) (hE : IsGlRep E) (θ : Fin n → ℝ) (S : Submodule ℂ M)
    (hC : ∀ ω : ℂ, ∀ y ∈ S, Capelli.capelliC E ω y = (∏ t, (ω + ((θ t : ℝ) : ℂ))) • y)
    (f : Fin n → M) (hf : ∀ c, f c ∈ S) : prodShift (eeV E) θ f = 0 := by
  cases n with
  | zero =>
    funext i
    exact i.elim0
  | succ m => exact prodShift_eeV_of_capelli E hE θ S hC f hf
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
