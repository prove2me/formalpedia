-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Cx.fib_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:34:21.992666+00:00
-- url     : https://prove2.me/submissions/749542b6-a706-47bd-8e69-0df62589d6b1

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
variable {K L N : Cx A}
namespace UpperTheory.V.AlgebraTools.Cx
theorem _root_.solution (φ : Hom K L) (n : ℕ) (x : K.X n) (y : L.up n) :
    (fib φ).d n (x, y) = (K.d n x, show L.X n from φ.f n x - L.upD n y) := rfl
end UpperTheory.V.AlgebraTools.Cx
