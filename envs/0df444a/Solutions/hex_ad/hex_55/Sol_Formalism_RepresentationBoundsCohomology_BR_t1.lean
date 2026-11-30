-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.t1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:45:21.765689+00:00
-- url     : https://prove2.me/submissions/df20db3d-c17c-41b2-a611-e0cb37ce916a

import Definitions.hex_da.hex_76.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_FirstSummandRepresentation
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : FirstSummandRepresentation := by
  intro O A T' G _ _ _ _ _ _ r χ e₁ ε
  exact ⟨firstSummandRep O r χ e₁ ε, fun g b => rfl⟩
end Formalism.RepresentationBoundsCohomology.BR
