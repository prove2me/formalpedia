-- Prove2me | solution 1 for NewmanPenrose.real_tetrad_linear_independent
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T21:02:51.014145+00:00
-- url     : https://prove2.me/submissions/23ac84b9-7795-40ff-91e8-3b4683bcc273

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

lemma np_gram (T : NullTetrad) :
    minkC T.l T.l = 0 ∧ minkC T.n T.n = 0 ∧ minkC T.l T.n = -1 ∧ minkC T.n T.l = -1 ∧
    minkC (xVec T) (xVec T) = 1 / 2 ∧ minkC (yVec T) (yVec T) = 1 / 2 ∧
    minkC (xVec T) (yVec T) = 0 ∧ minkC (yVec T) (xVec T) = 0 ∧
    minkC T.l (xVec T) = 0 ∧ minkC T.l (yVec T) = 0 ∧
    minkC T.n (xVec T) = 0 ∧ minkC T.n (yVec T) = 0 ∧
    minkC (xVec T) T.l = 0 ∧ minkC (yVec T) T.l = 0 ∧
    minkC (xVec T) T.n = 0 ∧ minkC (yVec T) T.n = 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -, -⟩ := np_frame T
  refine ⟨T.hll, T.hnn, T.hln, by rw [minkC_symm]; exact T.hln, f1, f2, f3,
    by rw [minkC_symm]; exact f3, f4, f5, f6, f7, by rw [minkC_symm]; exact f4,
    by rw [minkC_symm]; exact f5, by rw [minkC_symm]; exact f6, by rw [minkC_symm]; exact f7⟩

lemma np_vec_eq (T : NullTetrad) (v : Sp) (a b c d : ℂ)
    (hv : ∀ i, v i = a * T.l i + b * T.n i + c * xVec T i + d * yVec T i) :
    v = a • T.l + b • T.n + c • xVec T + d • yVec T := by
  funext i; rw [hv i]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem solution (T : NewmanPenrose.NullTetrad)
    (a b c d : ℂ)
    (h : ∀ i, a * T.l i + b * T.n i + c * NewmanPenrose.xVec T i
      + d * NewmanPenrose.yVec T i = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hv := np_vec_eq T 0 a b c d (fun i => (h i).symm)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := np_gram T
  have e : ∀ w : Sp, minkC (a • T.l + b • T.n + c • xVec T + d • yVec T) w = 0 := by
    intro w; rw [← hv]; exact np_minkC_zero_left w
  have en := e T.n; have el := e T.l; have ex := e (xVec T); have ey := e (yVec T)
  simp only [minkC_add_left, minkC_smul_left, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    g12, g13, g14, g15, g16] at en el ex ey
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -en
  · linear_combination -el
  · linear_combination 2 * ex
  · linear_combination 2 * ey
