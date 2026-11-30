-- Prove2me | solution 1 for NewmanPenrose.tetrad_pairings_bar
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T21:02:45.780201+00:00
-- url     : https://prove2.me/submissions/3e20ac40-0346-4708-9fd8-996b2a876ef3

import Mathlib
import Definitions.hex_cd.hex_10.Def_NewmanPenrose

set_option autoImplicit false
open NewmanPenrose

lemma np_minkC_zero_left (w : Sp) : minkC 0 w = 0 := by simp [minkC]

lemma np_x_eq (T : NullTetrad) : xVec T = (1/2 : ℂ) • T.m + (1/2 : ℂ) • mbar T := by
  have h1 := m_eq_re_im T.m
  have h2 := mbar_eq_re_im T.m
  funext i
  have a := congrFun h1 i
  have b := congrFun h2 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a b ⊢
  show reVec T.m i = 1/2 * T.m i + 1/2 * cconj T.m i
  rw [b, a]; ring

lemma np_y_eq (T : NullTetrad) :
    yVec T = (-Complex.I/2 : ℂ) • T.m + (Complex.I/2 : ℂ) • mbar T := by
  have h1 := m_eq_re_im T.m
  have h2 := mbar_eq_re_im T.m
  funext i
  have a := congrFun h1 i
  have b := congrFun h2 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a b ⊢
  show imVec T.m i = -Complex.I/2 * T.m i + Complex.I/2 * cconj T.m i
  rw [b, a]; ring_nf; rw [Complex.I_sq]; ring

lemma np_bar (T : NullTetrad) :
    minkC T.l (mbar T) = 0 ∧ minkC T.n (mbar T) = 0 ∧
    minkC (mbar T) (mbar T) = 0 ∧ minkC (mbar T) T.m = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mbar, minkC_conj_right T.hreal_l, T.hlm]; simp
  · rw [mbar, minkC_conj_right T.hreal_n, T.hnm]; simp
  · rw [mbar, ← minkC_conj_both, T.hmm]; simp
  · rw [minkC_symm]; exact T.hmmbar

lemma np_frame (T : NullTetrad) :
    minkC (xVec T) (xVec T) = 1 / 2
    ∧ minkC (yVec T) (yVec T) = 1 / 2
    ∧ minkC (xVec T) (yVec T) = 0
    ∧ minkC T.l (xVec T) = 0
    ∧ minkC T.l (yVec T) = 0
    ∧ minkC T.n (xVec T) = 0
    ∧ minkC T.n (yVec T) = 0
    ∧ IsReal (xVec T)
    ∧ IsReal (yVec T) := by
  obtain ⟨b1, b2, b3, b4⟩ := np_bar T
  have b5 : minkC T.m (mbar T) = 1 := T.hmmbar
  have hm := T.hmm; have hlm := T.hlm; have hnm := T.hnm
  have hI := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, cconj_reVec _, cconj_imVec _⟩ <;>
  simp only [np_x_eq, np_y_eq, minkC_add_left, minkC_add_right, minkC_smul_left,
    minkC_smul_right, b1, b2, b3, b4, b5, hm, hlm, hnm] <;> ring_nf <;> simp [hI] <;> ring

theorem solution (T : NewmanPenrose.NullTetrad) :
    NewmanPenrose.minkC T.l (NewmanPenrose.mbar T) = 0
    ∧ NewmanPenrose.minkC T.n (NewmanPenrose.mbar T) = 0
    ∧ NewmanPenrose.minkC (NewmanPenrose.mbar T) (NewmanPenrose.mbar T) = 0
    ∧ NewmanPenrose.minkC (NewmanPenrose.mbar T) T.m = 1 := np_bar T
