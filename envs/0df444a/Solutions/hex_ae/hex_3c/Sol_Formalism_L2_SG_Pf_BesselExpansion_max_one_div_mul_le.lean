-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.max_one_div_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:45:59.397919+00:00
-- url     : https://prove2.me/submissions/ba30af9c-a36f-4fde-99aa-7fc7ed6d72e9

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution (α g : ℝ) (hα : 0 < α) (hg : 0 < g) :
    max 1 (1 / (α * g)) ≤ max 1 α⁻¹ * max 1 (1 / g) := by
  refine max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · have e1 : 1 / (α * g) = α⁻¹ * (1 / g) := by field_simp
    rw [e1]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (le_trans zero_le_one (le_max_left _ _))
end Formalism.L2.SG.Pf.BesselExpansion
