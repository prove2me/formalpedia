-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.vanish_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:28.925481+00:00
-- url     : https://prove2.me/submissions/df51e0a1-05a8-4751-b1d9-1b0e8532b67f

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_ab.hex_40.Thm_GlobalTheory_SymSqForm_Good_diag_factor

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
theorem _root_.solution (hf : Good f) (i j k l : Fin n)
    (h : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) : f (Q (e i) (e j)) (Q (e k) (e l)) = 0 := by
  by_contra hF
  have cnt : ∀ m : Fin n, (if i = m then 1 else 0) + (if j = m then 1 else 0) =
      (if k = m then 1 else 0) + (if l = m then (1 : ℕ) else 0) := by
    intro m
    have h0 := hf.diag_factor (fun a => if a = m then Complex.I else 1)
      (by intro a; split_ifs <;> simp [Complex.star_def]) i j k l
    have h1 : (fun a => if a = m then Complex.I else 1) i * (fun a => if a = m then Complex.I else 1) j *
        star ((fun a => if a = m then Complex.I else 1) k * (fun a => if a = m then Complex.I else 1) l)
        = 1 := by
      have := h0.symm.trans (one_mul _).symm
      exact mul_right_cancel₀ hF this
    dsimp only at h1
    split_ifs at h1 ⊢ <;> simp [Complex.ext_iff, Complex.star_def] at h1 ⊢ <;> norm_num at h1
  have hi := cnt i
  have hj := cnt j
  simp only [if_true] at hi hj
  split_ifs at hi hj <;> first | omega | (apply h; subst_vars; tauto)
end Good
end GlobalTheory.SymSqForm
