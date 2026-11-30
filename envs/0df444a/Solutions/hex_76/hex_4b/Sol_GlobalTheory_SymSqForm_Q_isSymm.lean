-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Q_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:42.744684+00:00
-- url     : https://prove2.me/submissions/dca7f0a4-1f8a-4c5e-9ecb-737a3afb8e8a

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
namespace GlobalTheory.SymSqForm
theorem _root_.solution (x y : Fin n → ℂ) : (Q x y).IsSymm := by
  unfold Q IsSymm; rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]
end GlobalTheory.SymSqForm
