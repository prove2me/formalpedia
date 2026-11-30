-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.subst_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:30:07.681608+00:00
-- url     : https://prove2.me/submissions/4a4d43e4-5fa5-4eb2-b2e2-2c4a867e1554

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff
import Theorems.hex_c6.hex_1c.Thm_UpperTheory_V_AlgebraTools_matRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.matRep_apply

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution {k n : Type} [CommRing k] [Fintype n] (A : Matrix n n k) (i : n) :
    subst A (MvPolynomial.X i) = ∑ j, A j i • MvPolynomial.X j := by
  simp [subst]
end UpperTheory.V.AlgebraTools
