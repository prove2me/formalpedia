-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.nxt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:11.590641+00:00
-- url     : https://prove2.me/submissions/9be8cfcc-027f-43ea-8da9-f5319482c59f

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN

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
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution (he0 : ∀ a, e0 a ∈ I.Lf) (hz0 : z0 ∈ I.Lf) (a : Fin r) : nxt e0 z0 a ∈ I.Lf := by
  unfold Formalism.L2.SG.HidaSetting.nxt
  split_ifs with h
  · exact he0 _
  · exact hz0
end PI.UnitaryDimensionFormula.unitaryCongruence
