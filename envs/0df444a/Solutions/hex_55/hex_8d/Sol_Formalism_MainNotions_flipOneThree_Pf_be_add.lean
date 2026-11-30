-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.be_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:11:03.010508+00:00
-- url     : https://prove2.me/submissions/47d45774-ba4e-4698-8dde-be13befaae11

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (F : Vsp R.Kf lam0) (G G' : Module.Dual R.Kf (Vsp R.Kf lam0)) :
    be p 1 lam0 F (G + G') = be p 1 lam0 F G + be p 1 lam0 F G' := rfl
end Formalism.MainNotions.flipOneThree.Pf
