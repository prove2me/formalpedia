-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:58:05.711113+00:00
-- url     : https://prove2.me/submissions/ea180c75-0201-434a-bf46-3829622cd289

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_7d.hex_0c.Thm_GlobalTheory_SymSqForm_Good_smul_left
import Theorems.hex_93.hex_31.Thm_GlobalTheory_SymSqForm_Good_vanish_basis
import Theorems.hex_e9.hex_82.Thm_GlobalTheory_SymSqForm_sym_expand
import Theorems.hex_b1.hex_03.Thm_GlobalTheory_SymSqForm_Good_sum_left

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
theorem _root_.solution (hf : Good f) (h0 : ∀ a, f (Q (e a) (e a)) (Q (e a) (e a)) = 0)
    (Z W : Matrix (Fin n) (Fin n) ℂ) (hZ : Z.IsSymm) (hW : W.IsSymm) : f Z W = 0 := by
  have key : ∀ i j, f (Q (e i) (e j)) W = 0 := by
    intro i j
    rw [hf.2.1 W (Q _ _), sym_expand W hW]
    simp [hf.sum_left, hf.smul_left, hf.vanish_basis h0]
  rw [sym_expand Z hZ]
  simp [hf.sum_left, hf.smul_left, key]
end Good
end GlobalTheory.SymSqForm
