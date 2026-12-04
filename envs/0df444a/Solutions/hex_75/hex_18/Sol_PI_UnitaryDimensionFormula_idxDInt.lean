-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.idxDInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:22.772709+00:00
-- url     : https://prove2.me/submissions/8cdd1519-6270-46ab-b528-9fa0a7c650c0

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_3d.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDSI
import Theorems.hex_25.hex_71.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_int
import Theorems.hex_29.hex_92.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sigA_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open PI PI.UnitaryDimensionFormula
namespace PI.UnitaryDimensionFormula
theorem _root_.solution : IdxDInt := fun I =>
  ⟨fun _ hx _ hy => unitaryCongruence.hA_int I hx hy, fun _ hc => unitaryCongruence.sigA_mem I hc⟩
end PI.UnitaryDimensionFormula
