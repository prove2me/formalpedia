-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.cJd_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:23:56.742509+00:00
-- url     : https://prove2.me/submissions/69be4942-177d-4b4d-833a-2811fae9ca5d

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Theorems.hex_98.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_entry_le_frob
import Theorems.hex_ab.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_JgJ_entry
import Theorems.hex_d5.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_cJd_eq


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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution (x₁ : Fin (2 * r + k + 1) → ℂ) (c : Fin (2 * r + k + 1)) {g : Mat k r}
    (hg : Formalism.REAL.inUJ ε g) : ‖cJd x₁ (Pi.single c 1) g‖ ≤ (∑ j, ‖x₁ j‖) * frob g := by
  rw [cJd_eq x₁ _ hg, cL, single_dotProduct, one_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, JgJ_entry, mul_comm]
  exact mul_le_mul_of_nonneg_left (entry_le_frob g j c) (norm_nonneg _)
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
