-- Prove2me | solution 2 for GlobalTheory.T.relevantLift_normalisedData_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:34.899296+00:00
-- url     : https://prove2.me/submissions/3be901f1-f147-4cc8-9d43-faa283b2e949

import Mathlib
import Definitions.hex_a6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelevantLiftNormalisedDataExist
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_cf.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelevantLiftNormalisedDataExistStatement
import Theorems.hex_c2.hex_78.Thm_GlobalTheory_pinAll_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), PinAll (Y := Y) u u' := by
  first | exact @GlobalTheory.pinAll_all | exact GlobalTheory.pinAll_all | (intros; apply GlobalTheory.pinAll_all <;> assumption)
end _root_.GlobalTheory.T
