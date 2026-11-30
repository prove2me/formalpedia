-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:36:45.970379+00:00
-- url     : https://prove2.me/submissions/ad7253fa-6042-4cf0-bea0-5e2332dfbab0

import Definitions.hex_cd.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulUpdate
import Definitions.hex_1d.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FormValuationGeNegDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (X : Sys p) (v : X.Pl) (i J : ℕ) (F : X.Fm J) : TtLinF X v i J F = X.Tt v i J F := rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
