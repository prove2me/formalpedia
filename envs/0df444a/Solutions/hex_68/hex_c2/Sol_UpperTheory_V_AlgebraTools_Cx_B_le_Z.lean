-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Cx.B_le_Z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:33:26.840799+00:00
-- url     : https://prove2.me/submissions/85b4a0d6-978c-452e-a2aa-33dd58757bbf

import Mathlib
import Definitions.hex_b9.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ContinuousContractNth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
attribute [instance] Cx.grp Cx.mod
open UpperTheory.V.AlgebraTools.Cx
variable {A : Type} [CommRing A]
namespace UpperTheory.V.AlgebraTools.Cx
theorem _root_.solution (K : Cx A) (n : ℕ) : K.B n ≤ K.Z n := by
  rcases n with _ | n
  · exact bot_le
  · exact fun _ ⟨y, hy⟩ => hy ▸ K.dd n y
end UpperTheory.V.AlgebraTools.Cx
