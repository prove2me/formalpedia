-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding.eq_blockW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:28:13.53508+00:00
-- url     : https://prove2.me/submissions/936dda19-4741-47af-ae4a-483ae92014e3

import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
import Theorems.hex_2f.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_col_std
import Theorems.hex_1b.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_row_zero
import Theorems.hex_41.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_bw_col
import Theorems.hex_82.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_bw_ee
import Theorems.hex_3b.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_bw_off
import Theorems.hex_32.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_ex_eB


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
theorem _root_.solution {s : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hs : s ∈ UWset k r (z0 k r)) : s = Formalism.MainNotions.S.blockW k r (blk s) := by
  ext i j
  by_cases hj : bl k r j
  · by_cases hi : bl k r i
    · obtain ⟨qi, rfl⟩ := ex_eB hi
      obtain ⟨qj, rfl⟩ := ex_eB hj
      rw [bw_ee]; rfl
    · rw [bw_off _ hi hj, row_zero hs hi hj]
  · rw [bw_col _ _ hj, col_std hs hj]
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
