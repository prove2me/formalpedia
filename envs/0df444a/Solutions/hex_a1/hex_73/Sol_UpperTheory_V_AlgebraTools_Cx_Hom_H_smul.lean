-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Cx.Hom.H_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:13.32448+00:00
-- url     : https://prove2.me/submissions/7a0d7be5-7fc5-4eb3-8968-f4ef345e2ee8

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
open UpperTheory.V.AlgebraTools.Cx.Hom
variable {K L N : Cx A}
namespace UpperTheory.V.AlgebraTools.Cx.Hom
theorem _root_.solution (a : A) (φ : Hom K L) (n : ℕ) (x : K.H n) : (φ.smul a).H n x = a • φ.H n x :=
  Submodule.Quotient.induction_on _ x fun _ => rfl
end UpperTheory.V.AlgebraTools.Cx.Hom
