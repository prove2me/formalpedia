-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:36.574024+00:00
-- url     : https://prove2.me/submissions/824299fa-5030-453c-9a92-1f8cc2a8c51a

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_a8.hex_5a.Thm_GlobalTheory_SymSqForm_Good_add_left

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
theorem _root_.solution (hf : Good f) (Z W W') : f Z (W + W') = f Z W + f Z W' := by
  rw [hf.2.1 (W + W') Z, hf.add_left, star_add, ← hf.2.1, ← hf.2.1]
end Good
end GlobalTheory.SymSqForm
