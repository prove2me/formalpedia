-- Prove2me | solution 1 for PI.SmithWork.isUnit_one_add_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:37.892234+00:00
-- url     : https://prove2.me/submissions/8e76123e-2be3-48ab-8aab-d80b73263c7d

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
import Theorems.hex_b6.hex_3b.Thm_PI_SmithWork_isUnit_of_mul_eq_one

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
theorem _root_.solution (u v : ι → R) (h : v ⬝ᵥ u = 0) :
    IsUnit (1 + vecMulVec u v) := by
  have hT : vecMulVec u v * vecMulVec u v = 0 := by
    rw [vecMulVec_mul_vecMulVec, h]; ext; simp [vecMulVec_apply]
  apply isUnit_of_mul_eq_one (B := 1 - vecMulVec u v)
  rw [add_mul, mul_sub, mul_sub, hT]; simp
end PI.SmithWork
