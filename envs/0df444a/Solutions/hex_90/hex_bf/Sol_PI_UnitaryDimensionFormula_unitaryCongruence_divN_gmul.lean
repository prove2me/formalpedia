-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.divN_gmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:23:48.348586+00:00
-- url     : https://prove2.me/submissions/40699ea1-e5db-455d-b5d5-71b3a194a32c

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_f4.hex_26.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_inv_g

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ)
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution (hg : g ≠ 0) (t : I.E ⊗[I.F] Af I.F) : divN I g ((g : I.E ⊗[I.F] Af I.F) * t) = t := by
  unfold Formalism.L2.SG.HidaSetting.divN
  rw [← mul_assoc, inv_g I g hg, one_mul]
end PI.UnitaryDimensionFormula.unitaryCongruence
