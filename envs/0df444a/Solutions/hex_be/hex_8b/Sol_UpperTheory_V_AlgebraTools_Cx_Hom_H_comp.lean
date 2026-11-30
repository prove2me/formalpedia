-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Cx.Hom.H_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:33:29.736936+00:00
-- url     : https://prove2.me/submissions/9f29f28a-d62a-4d50-a0a4-f50b1e5d4841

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
theorem _root_.solution (ψ : Hom L N) (φ : Hom K L) (n : ℕ) (x : K.H n) :
    (ψ.comp φ).H n x = ψ.H n (φ.H n x) :=
  Submodule.Quotient.induction_on _ x fun _ => rfl
end UpperTheory.V.AlgebraTools.Cx.Hom
