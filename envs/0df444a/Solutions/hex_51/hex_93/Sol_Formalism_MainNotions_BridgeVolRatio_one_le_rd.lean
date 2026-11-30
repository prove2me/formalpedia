-- Prove2me | solution 1 for Formalism.MainNotions.BridgeVolRatio.one_le_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:59.605588+00:00
-- url     : https://prove2.me/submissions/a9c952f1-f36a-44e3-96e2-4274a6eafcca

import Definitions.hex_75.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeDeepQ
import Definitions.hex_4f.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGen
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_f1.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeVolRatio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeVolRatio
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.BridgeDeepQ
open scoped ENNReal TensorProduct
namespace Formalism.MainNotions.BridgeVolRatio
theorem _root_.solution (I : AutInst) : 1 ≤ I.rd := by
  unfold AutInst.rd
  have hd : (1 : ℝ) ≤ |(NumberField.discr I.E : ℝ)| := by
    have h0 : NumberField.discr I.E ≠ 0 := NumberField.discr_ne_zero I.E
    have : (1 : ℤ) ≤ |NumberField.discr I.E| := Int.one_le_abs h0
    exact_mod_cast this
  exact Real.one_le_rpow hd (by positivity)
end Formalism.MainNotions.BridgeVolRatio
