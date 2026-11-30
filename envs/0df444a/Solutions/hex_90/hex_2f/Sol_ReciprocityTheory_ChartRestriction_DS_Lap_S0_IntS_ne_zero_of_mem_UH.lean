-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS.ne_zero_of_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:23:41.944364+00:00
-- url     : https://prove2.me/submissions/ec1eadf4-e050-4767-90d6-abcb44d8e672

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
import Theorems.hex_ba.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_UH_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS
open Formalism.QuantumDeterminants
variable (k r : ℕ)
variable {k r}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS
theorem _root_.solution {g : Mat k r} (hg : g ∈ UH (Hpk k r)) : g ≠ 0 := by
  intro h
  have := UH_mul_inv hg
  rw [h, Matrix.zero_mul] at this
  exact zero_ne_one this
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS
