-- Prove2me | solution 1 for Formalism.L2.SG.NonRelPf.nexpE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:48:56.940457+00:00
-- url     : https://prove2.me/submissions/da099187-7f41-4b24-ac10-79d0d2f4a088

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
attribute [local instance] qMod
variable {F : FlagG S r T} {Y : Module.End E S.V} (s : E)
variable {s}
namespace Formalism.L2.SG.NonRelPf
theorem _root_.solution (hY : Y ∈ F.LieN) (x : S.V) : nexpE hY s x = nexp Y s x := rfl
end Formalism.L2.SG.NonRelPf
