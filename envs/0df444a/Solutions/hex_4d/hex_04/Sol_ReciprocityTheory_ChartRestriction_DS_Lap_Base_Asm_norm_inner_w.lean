-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm.norm_inner_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:53:00.68376+00:00
-- url     : https://prove2.me/submissions/7a14a864-f1c7-43db-9824-4fa08d3245ef

import Definitions.hex_5d.hex_ce.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_AssemblyStatement
import Definitions.hex_f8.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnipotentExpHaarSqrtBound
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_15.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HWExists
import Definitions.hex_53.hex_8a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_Assembly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : S7.KType ε Λ) (A : T.V →L[ℂ] T.V) :
    ‖⟪T.w, A T.w⟫_ℂ‖ ≤ ‖A‖ := by
  calc ‖⟪T.w, A T.w⟫_ℂ‖ ≤ ‖T.w‖ * ‖A T.w‖ := norm_inner_le_norm _ _
    _ ≤ ‖T.w‖ * (‖A‖ * ‖T.w‖) := by gcongr; exact A.le_opNorm _
    _ = ‖A‖ := by rw [T.w_norm]; ring
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm
