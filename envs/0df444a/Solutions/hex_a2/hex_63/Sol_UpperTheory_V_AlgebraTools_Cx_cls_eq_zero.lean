-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Cx.cls_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:34:20.732744+00:00
-- url     : https://prove2.me/submissions/83c6da8c-4edb-4245-824a-d3cbe9593d4a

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
theorem _root_.solution (K : Cx A) {n : ℕ} (z : K.Z n) : K.cls z = 0 ↔ z.1 ∈ K.B n :=
  (Submodule.Quotient.mk_eq_zero _).trans Submodule.mem_comap
end UpperTheory.V.AlgebraTools.Cx
