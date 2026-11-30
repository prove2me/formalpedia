-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.subst_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:37:17.614217+00:00
-- url     : https://prove2.me/submissions/2a911a90-470b-4ff7-8f54-ce38b448360b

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
theorem _root_.solution {k n : Type} [CommRing k] [Fintype n] [DecidableEq n] :
    subst (1 : Matrix n n k) = AlgHom.id k _ := by
  ext1 i
  simp [subst, Matrix.one_apply]
end UpperTheory.V.AlgebraTools
