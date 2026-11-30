-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.stmt6F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:06.289131+00:00
-- url     : https://prove2.me/submissions/723e042b-50fa-4f4d-89d2-bcb572a14e4b

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_e9.hex_71.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_stmt6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : ShareFromInputsFamily Fm := fun _ _ => stmt6 _
end Formalism.MainNotions.FormalGroupSystem.Pf
