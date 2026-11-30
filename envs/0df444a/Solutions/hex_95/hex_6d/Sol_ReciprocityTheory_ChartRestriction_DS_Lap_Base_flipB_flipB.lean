-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.flipB_flipB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:15:37.924916+00:00
-- url     : https://prove2.me/submissions/bb5cdd4f-5bdf-41a1-99c3-2e6d597a19c8

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_6a.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExpChart
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Theorems.hex_95.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_flipB_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants
open scoped Matrix.Norms.Operator
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution (a : Fin (2 * r + k + 1)) : flipB k r (flipB k r a) = a := by
  have ha := a.isLt
  apply Fin.ext
  rw [flipB_val, flipB_val]
  split_ifs <;> omega
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
