-- Prove2me | solution 1 for PI.SmithWork.Eqv.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:32:38.667321+00:00
-- url     : https://prove2.me/submissions/7e6e7950-48b4-4245-8f29-29e928dc1d64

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
namespace Eqv
theorem _root_.solution (A : Matrix ι ι R) : Eqv A A :=
  ⟨1, 1, isUnit_one, isUnit_one, by simp⟩
end Eqv
end PI.SmithWork
