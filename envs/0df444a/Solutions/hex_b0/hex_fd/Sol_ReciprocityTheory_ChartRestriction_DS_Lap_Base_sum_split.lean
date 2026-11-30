-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.sum_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T14:33:06.554057+00:00
-- url     : https://prove2.me/submissions/025d8ecc-9ddc-437c-8edb-6c5315bc6668

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_d3.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExistsCyclic
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula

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
open Matrix Formalism.QuantumDeterminants Finset
open scoped Matrix.Norms.Operator
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution (f : Fin (2 * r + k + 1) → ℂ) :
    ∑ i, f i = ∑ j : Fin k, f ⟨j.val, by omega⟩ + ∑ s : Fin (2 * r + 1), f ⟨k + s.val, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (show k + (2 * r + 1) = 2 * r + k + 1 by omega)), Fin.sum_univ_add]
  rfl
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
