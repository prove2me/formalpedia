-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.isFilB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:52:07.65678+00:00
-- url     : https://prove2.me/submissions/c9ac6cf7-a7e3-4602-a19e-2a664a8f66f3

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_6a.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExpChart
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Theorems.hex_89.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_levB_le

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
theorem _root_.solution : IsFil (levF (levB k r)) (2 * r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij X hX a b hab
    exact hX a b (by omega)
  · intro i j x y hx hy a b hab
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    by_cases h1 : levB k r c < levB k r a + i + 1
    · rw [hx a c h1, zero_mul]
    · rw [hy c b (by omega), mul_zero]
  · rw [eq_bot_iff]
    intro X hX
    rw [Submodule.mem_bot]
    ext a b
    have := levB_le (k := k) (r := r) b
    exact hX a b (by omega)
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
