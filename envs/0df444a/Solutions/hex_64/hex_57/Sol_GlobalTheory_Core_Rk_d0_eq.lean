-- Prove2me | solution 1 for GlobalTheory.Core.Rk.d0_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:45:52.452951+00:00
-- url     : https://prove2.me/submissions/423f2143-69bc-46f0-b04e-cda24324760e

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
theorem _root_.solution : d0 D u = D.duS u := (D.s_Cu u).finrank_eq
end GlobalTheory.Core.Rk
