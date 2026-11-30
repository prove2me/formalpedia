-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.exists_blockW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:30:39.569623+00:00
-- url     : https://prove2.me/submissions/ca2c5ccd-63a5-4716-ac77-5567d157fbec

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Theorems.hex_66.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_colStd_iff
import Theorems.hex_1d.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_mem_UJ_allPos
import Theorems.hex_b1.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_blk_unitary
import Theorems.hex_9d.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_eq_blockW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
theorem _root_.solution {y : Mat k r} (hy : y ∈ UH (Hpk k r)) (hc : ColStd y)
    (h0 : y *ᵥ z0 k r = z0 k r) :
    ∃ h₀ ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k), y = Formalism.MainNotions.S.blockW k r h₀ := by
  have hm : y ∈ UWset k r (z0 k r) := ⟨hy, (colStd_iff y).mp hc, h0⟩
  exact ⟨StandardBasisEmbedding.blk y, mem_UJ_allPos.mpr (Matrix.mem_unitaryGroup_iff'.mp (StandardBasisEmbedding.blk_unitary hm)),
    StandardBasisEmbedding.eq_blockW hm⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
