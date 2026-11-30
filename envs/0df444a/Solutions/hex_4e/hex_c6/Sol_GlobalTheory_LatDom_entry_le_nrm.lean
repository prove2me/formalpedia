-- Prove2me | solution 1 for GlobalTheory.LatDom.entry_le_nrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:17:36.135131+00:00
-- url     : https://prove2.me/submissions/006dd32a-cdb4-48f4-b6c4-c761a86d4c75

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution (x : MatInf E j) (w a b) : ‖x w a b‖ ≤ nrm x :=
  (norm_le_pi_norm (x w a) b).trans ((norm_le_pi_norm (x w) a).trans
    (norm_le_pi_norm (show InfinitePlace E → Fin j → Fin j → ℂ from x) w))
end GlobalTheory.LatDom
