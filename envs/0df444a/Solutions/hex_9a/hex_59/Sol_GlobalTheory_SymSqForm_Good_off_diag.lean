-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.off_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:51.614324+00:00
-- url     : https://prove2.me/submissions/adec5e81-cff8-49c1-80df-3c3ef35bceda

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_02.hex_66.Thm_GlobalTheory_SymSqForm_Q_comm
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_SymSqForm_Q_add_left
import Theorems.hex_eb.hex_c7.Thm_GlobalTheory_SymSqForm_Q_smul_left
import Theorems.hex_0d.hex_e5.Thm_GlobalTheory_SymSqForm_Q_add_right
import Theorems.hex_3e.hex_bd.Thm_GlobalTheory_SymSqForm_Q_smul_right
import Theorems.hex_a8.hex_5a.Thm_GlobalTheory_SymSqForm_Good_add_left
import Theorems.hex_7d.hex_0c.Thm_GlobalTheory_SymSqForm_Good_smul_left
import Theorems.hex_94.hex_2f.Thm_GlobalTheory_SymSqForm_Good_smul_right
import Theorems.hex_9d.hex_83.Thm_GlobalTheory_SymSqForm_Good_add_right
import Theorems.hex_da.hex_07.Thm_GlobalTheory_SymSqForm_Good_inv_Q
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_SymSqForm_Good_vanish_off
import Theorems.hex_3f.hex_bb.Thm_GlobalTheory_SymSqForm_refl_mem
import Theorems.hex_c4.hex_f7.Thm_GlobalTheory_SymSqForm_refl_apply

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
    (i j : Fin n) (hij : i ≠ j) : f (Q (e i) (e j)) (Q (e i) (e j)) = 0 := by
  set u : Fin n → ℂ := e i + (2:ℂ) • e j with hu_def
  have hu : star u = u := by
    ext x; simp only [u, e, Pi.star_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp
  have huu : u ⬝ᵥ u = 5 := by
    simp [u, e, hij, Ne.symm hij]; norm_num
  have hk := refl_mem u (2/5) hu (by simp) (by rw [huu]; ring)
  have hki : (1 - (2/5:ℂ) • vecMulVec u u) *ᵥ e i = (3/5 : ℂ) • e i + (-4/5 : ℂ) • e j := by
    rw [refl_apply]
    have : u ⬝ᵥ e i = 1 := by simp [u, e, hij, Ne.symm hij]
    rw [this, hu_def]; module
  have hQ : Q ((3/5:ℂ) • e i + (-4/5:ℂ) • e j) ((3/5:ℂ) • e i + (-4/5:ℂ) • e j) =
      (9/25:ℂ) • Q (e i) (e i) + (-24/25:ℂ) • Q (e i) (e j) + (16/25:ℂ) • Q (e j) (e j) := by
    rw [Q_add_left, Q_add_right, Q_add_right, Q_smul_left, Q_smul_left, Q_smul_left, Q_smul_left,
      Q_smul_right, Q_smul_right, Q_smul_right, Q_smul_right, Q_comm (e j) (e i)]
    module
  have := hf.inv_Q ⟨_, hk⟩ (e i) (e i) (e i) (e i)
  simp only [hki, hQ, hf.add_left, hf.add_right, hf.smul_left, hf.smul_right, h0,
    hf.vanish_off i i i j (by simp [hij, Ne.symm hij]), hf.vanish_off i i j j (by simp [hij, Ne.symm hij]),
    hf.vanish_off i j i i (by simp [hij, Ne.symm hij]), hf.vanish_off i j j j (by simp [hij, Ne.symm hij]),
    hf.vanish_off j j i i (by simp [hij, Ne.symm hij]), hf.vanish_off j j i j (by simp [hij, Ne.symm hij])]
    at this
  norm_num at this
  exact this
end Good
end GlobalTheory.SymSqForm
