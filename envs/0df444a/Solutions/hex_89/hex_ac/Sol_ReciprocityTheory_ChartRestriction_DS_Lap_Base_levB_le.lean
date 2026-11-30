-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.levB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:43:16.694158+00:00
-- url     : https://prove2.me/submissions/bed03479-73ba-4d59-b4e4-9c208f60e173

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_6a.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExpChart
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart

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
theorem _root_.solution (a : Fin (2 * r + k + 1)) : levB k r a ≤ 2 * r := by
  have ha := a.isLt
  unfold levB
  split_ifs <;> omega
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
