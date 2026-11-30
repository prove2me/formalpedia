-- Prove2me | solution 1 for Formalism.L2.SG.NonRelPf.lie_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:33:08.680394+00:00
-- url     : https://prove2.me/submissions/04c2267c-9019-4676-a068-274ed700c85d

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Theorems.hex_82.hex_4c.Thm_Formalism_L2_SG_NonRelPf_Xa_mono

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
variable {F : FlagG S r T} {Y : Module.End E S.V}
namespace Formalism.L2.SG.NonRelPf
theorem _root_.solution (hY : Y ∈ F.LieN) {x : S.V} (hx : x ∈ F.X) : Y x ∈ F.X := by
  rw [← Xa_ge F (le_refl r)] at hx ⊢
  exact Xa_mono F (Nat.sub_le r 1) (lie_Xa hY le_rfl hx)
end Formalism.L2.SG.NonRelPf
