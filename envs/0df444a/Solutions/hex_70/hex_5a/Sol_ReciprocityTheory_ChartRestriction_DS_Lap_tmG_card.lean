-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.tmG_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:57.607963+00:00
-- url     : https://prove2.me/submissions/c0e01673-c7d8-4b46-97cd-c59693b5db88

import Definitions.hex_28.hex_c0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmETmapSmooth
import Definitions.hex_31.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TMapSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (n : ℕ) (ε : Fin n → Bool) : ∃ s : Bool, Fintype.card (S7.SgIxV ε s) = S7.q0 ε := by
  by_cases hpq : pOf ε ≤ qOf ε
  · refine ⟨true, ?_⟩
    rw [Fintype.card_subtype]
    show _ = min (pOf ε) (qOf ε)
    rw [min_eq_left hpq]
    rfl
  · refine ⟨false, ?_⟩
    rw [Fintype.card_subtype]
    show _ = min (pOf ε) (qOf ε)
    rw [min_eq_right (le_of_not_ge hpq)]
    rfl
end ReciprocityTheory.ChartRestriction.DS.Lap
