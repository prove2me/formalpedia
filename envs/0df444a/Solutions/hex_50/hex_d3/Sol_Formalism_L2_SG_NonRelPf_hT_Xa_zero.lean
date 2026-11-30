-- Prove2me | solution 1 for Formalism.L2.SG.NonRelPf.hT_Xa_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:38.376588+00:00
-- url     : https://prove2.me/submissions/2df89d53-3e64-4a7e-90a8-28d2e7aae51b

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
variable (F : FlagG S r T)
namespace Formalism.L2.SG.NonRelPf
theorem _root_.solution (f : S.V) (a : ℕ) (hf : ∀ b : Fin r, b.1 < a → S.hT f (F.e b) = 0) {x : S.V}
    (hx : x ∈ F.Xa a) : S.hT f x = 0 := by
  have hle : F.Xa a ≤ LinearMap.ker (S.hT f) := by
    unfold FlagG.Xa
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact LinearMap.mem_ker.mpr (hf b hb)
  exact LinearMap.mem_ker.mp (hle hx)
end Formalism.L2.SG.NonRelPf
