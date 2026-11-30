-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.conj_mem_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:28:14.362546+00:00
-- url     : https://prove2.me/submissions/9e36c921-22f1-42c0-b5ed-1b121a7f19ed

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Theorems.hex_af.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_det
import Theorems.hex_6c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_mul
import Theorems.hex_22.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_inv
import Theorems.hex_7b.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_Lev0_conj
import Theorems.hex_d8.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_sq
import Theorems.hex_71.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_mem_grpN_iff
import Theorems.hex_2c.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Nset_eq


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
theorem _root_.solution {a : Mat k r} (ha : a ∈ UH (Hpk k r)) (h1 : Lev0 a) (h2 : Lev0 a⁻¹) {m : Mat k r}
    (hm : m ∈ Nset k r) : a * m * a⁻¹ ∈ Nset k r := by
  rw [Nset_eq, mem_grpN_iff _ _ Hpk_sq] at hm ⊢
  refine ⟨?_, uh_mul (uh_mul ha hm.2) (uh_inv ha)⟩
  have := h1.conj h2 hm.1
  rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ (uh_det ha)] at this
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
