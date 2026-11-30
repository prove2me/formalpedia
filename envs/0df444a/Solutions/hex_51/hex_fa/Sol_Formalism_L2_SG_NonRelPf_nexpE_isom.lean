-- Prove2me | solution 1 for Formalism.L2.SG.NonRelPf.nexpE_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:06:49.370328+00:00
-- url     : https://prove2.me/submissions/4f492c33-b348-4367-b186-fc3d7245912e

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Theorems.hex_6a.hex_22.Thm_Formalism_L2_SG_NonRelPf_nexp_adj
import Theorems.hex_bd.hex_82.Thm_Formalism_L2_SG_NonRelPf_nexpE_apply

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
theorem _root_.solution (hY : Y ∈ F.LieN) (hs : star s = s) : nexpE hY s ∈ Formalism.HermitianLatticesTheory.isom S.hT := by
  show ∀ x y, S.hT (nexpE hY s x) (nexpE hY s y) = S.hT x y
  intro x y
  rw [nexpE_apply, nexpE_apply, nexp_adj hY hs, ← Module.End.mul_apply, nexp_neg_mul hY,
    Module.End.one_apply]
end Formalism.L2.SG.NonRelPf
