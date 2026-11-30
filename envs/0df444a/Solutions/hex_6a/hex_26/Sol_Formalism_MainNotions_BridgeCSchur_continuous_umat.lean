-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.continuous_umat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:50:37.462741+00:00
-- url     : https://prove2.me/submissions/d061446d-34c8-4121-ab7c-0b747dadf8bf

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution : Continuous (fun g : Formalism.REAL.UJ ε => umat g) := by
  first
  | exact Units.continuous_val.comp continuous_subtype_val
  | fun_prop
  | continuity
end Formalism.MainNotions.BridgeCSchur
