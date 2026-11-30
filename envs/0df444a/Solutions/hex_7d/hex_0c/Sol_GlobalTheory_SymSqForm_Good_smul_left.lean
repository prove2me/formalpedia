-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:52:31.886454+00:00
-- url     : https://prove2.me/submissions/3637df20-3f66-45d6-b57f-a93a9b4266ad

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_35.hex_02.Thm_GlobalTheory_SymSqForm_Good_zero_left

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
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}
namespace GlobalTheory.SymSqForm
namespace Good
theorem _root_.solution (hf : Good f) (a : ℂ) (Z W) : f (a • Z) W = a * f Z W := by
  simpa [hf.zero_left] using hf.1 a Z 0 W
end Good
end GlobalTheory.SymSqForm
