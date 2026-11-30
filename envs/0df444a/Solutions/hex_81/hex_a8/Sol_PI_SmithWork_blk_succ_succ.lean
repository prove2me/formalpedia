-- Prove2me | solution 1 for PI.SmithWork.blk_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:26:54.345075+00:00
-- url     : https://prove2.me/submissions/582f6ab5-1862-4626-9118-9268a38da868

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
variable {n : ℕ}
namespace PI.SmithWork
theorem _root_.solution (b : R) (D : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    blk b D i.succ k.succ = D i k := rfl
end PI.SmithWork
