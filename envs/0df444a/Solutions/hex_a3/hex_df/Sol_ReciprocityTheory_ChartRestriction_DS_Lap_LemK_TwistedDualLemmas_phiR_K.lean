-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas.phiR_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:32.651226+00:00
-- url     : https://prove2.me/submissions/daaaee50-270b-45cf-bea8-d6deb142e786

import Definitions.hex_ff.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
import Definitions.hex_90.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K2V
import Definitions.hex_da.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_DualLowestKTypeOfStandard
import Theorems.hex_2e.hex_c2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_phiR_conjT
import Theorems.hex_0e.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_phiR_J

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
theorem _root_.solution {ε : Fin n → Bool} {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset (ε ∘ Fin.rev)) :
    phiR k ∈ Kset ε := by
  obtain ⟨hu, hc⟩ := hk
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hu ⊢
    rw [← phiR_conjT, ← map_mul, hu, map_one]
  · rw [← phiR_J, ← map_mul, hc, map_mul]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
