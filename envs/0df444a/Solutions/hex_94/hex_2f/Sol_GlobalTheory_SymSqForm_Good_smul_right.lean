-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:01:06.33722+00:00
-- url     : https://prove2.me/submissions/39f004a6-786d-4f29-b7df-9de0236b3669

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_7d.hex_0c.Thm_GlobalTheory_SymSqForm_Good_smul_left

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
theorem _root_.solution (hf : Good f) (a : ℂ) (Z W) : f Z (a • W) = star a * f Z W := by
  rw [hf.2.1 (a • W) Z, hf.smul_left, star_mul, ← hf.2.1 W Z, mul_comm]
end Good
end GlobalTheory.SymSqForm
