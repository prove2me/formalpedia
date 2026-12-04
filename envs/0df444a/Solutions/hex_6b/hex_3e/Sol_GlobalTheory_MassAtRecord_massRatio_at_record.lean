-- Prove2me | solution 1 for GlobalTheory.MassAtRecord.massRatio_at_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:22:05.116278+00:00
-- url     : https://prove2.me/submissions/b8eaf186-f1f7-4ed7-96be-f8b31b648109

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_83.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMassRatioUnimodularDefiniteStatement
import Definitions.hex_75.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRatioStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_2e.hex_35.Thm_GlobalTheory_T_siegel_massRatio_unimodular_definite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.MassAtRecord
namespace GlobalTheory.MassAtRecord
theorem _root_.solution : ∀ D : D7, UnitaryVolumeMass.stMassRatio D := fun D => by
  letI := D.host.cmStar
  exact fun j hj V V' _ _ _ _ _ _ _ _ f f' L L' hs hs' ho ho' =>
    GlobalTheory.T.siegel_massRatio_unimodular_definite D.host.E D.sp.cm.cmUnram j hj V V' f f' L L' hs hs' ho ho'
end GlobalTheory.MassAtRecord
