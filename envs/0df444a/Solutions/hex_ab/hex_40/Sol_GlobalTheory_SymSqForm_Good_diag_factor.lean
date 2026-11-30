-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.diag_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:14.105597+00:00
-- url     : https://prove2.me/submissions/bc8372ea-8e91-4f3a-9f88-d8ee894dd612

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_eb.hex_c7.Thm_GlobalTheory_SymSqForm_Q_smul_left
import Theorems.hex_3e.hex_bd.Thm_GlobalTheory_SymSqForm_Q_smul_right
import Theorems.hex_7d.hex_0c.Thm_GlobalTheory_SymSqForm_Good_smul_left
import Theorems.hex_94.hex_2f.Thm_GlobalTheory_SymSqForm_Good_smul_right
import Theorems.hex_da.hex_07.Thm_GlobalTheory_SymSqForm_Good_inv_Q
import Theorems.hex_61.hex_1d.Thm_GlobalTheory_SymSqForm_diag_mem
import Theorems.hex_e5.hex_ea.Thm_GlobalTheory_SymSqForm_diag_e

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
theorem _root_.solution (hf : Good f) (d : Fin n → ℂ) (hd : ∀ a, star (d a) * d a = 1)
    (i j k l : Fin n) :
    f (Q (e i) (e j)) (Q (e k) (e l)) =
      (d i * d j) * star (d k * d l) * f (Q (e i) (e j)) (Q (e k) (e l)) := by
  have := hf.inv_Q ⟨diagonal d, diag_mem d hd⟩ (e i) (e j) (e k) (e l)
  simp only [diag_e, Q_smul_left, Q_smul_right, hf.smul_left, hf.smul_right, star_mul] at this
  rw [star_mul]
  exact this.symm.trans (by ring)
end Good
end GlobalTheory.SymSqForm
