-- Prove2me | solution 1 for PI.SmithWork.addCol_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:30.719628+00:00
-- url     : https://prove2.me/submissions/9fe5e008-d80a-417a-8e02-fc2f010b8bf1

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
theorem _root_.solution (s : ι → R) (i : ι) (B : Matrix ι ι R) (a c : ι) :
    (B * (1 + vecMulVec (Pi.single i 1) s)) a c = B a c + B a i * s c := by
  rw [mul_add, mul_one, mul_vecMulVec, mulVec_single_one]
  simp [vecMulVec_apply]
end PI.SmithWork
