-- Prove2me | solution 1 for PI.SmithWork.isUnit_of_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:32:44.9511+00:00
-- url     : https://prove2.me/submissions/9af92530-de7e-4b19-a3fb-4c14f6f9e11b

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace PI.SmithWork
theorem _root_.solution {A B : Matrix ι ι R} (h : A * B = 1) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).2 (Matrix.isUnit_det_of_right_inverse h)
end PI.SmithWork
