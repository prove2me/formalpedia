-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives.sg_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:43:24.809121+00:00
-- url     : https://prove2.me/submissions/8c75dbaa-5c06-4112-a455-e8bda1f6ce35

import Definitions.hex_5c.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepDownStatement
import Definitions.hex_be.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HasDerivAtExp
import Theorems.hex_98.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_sg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives
theorem _root_.solution (k r : ℕ) (i : Fin (2 * r + k + 1)) : (sg k r i).val = r + k ↔ i.val = r + k := by
  rw [sg_val]; split_ifs <;> omega
end ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives
