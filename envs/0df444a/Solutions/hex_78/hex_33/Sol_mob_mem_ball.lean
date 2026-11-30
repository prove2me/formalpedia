-- Prove2me | solution 1 for mob_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:25:29.116726+00:00
-- url     : https://prove2.me/submissions/25eb766b-20b4-4aa0-bbcc-bdfd9926e5a1

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem solution {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    mob a z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at ha hz ⊢
  have ha2 : Complex.normSq a < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hz2 : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hd : ‖(starRingEnd ℂ) a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
  have hne : 1 - (starRingEnd ℂ) a * z ≠ 0 := by
    intro h
    have h' : (starRingEnd ℂ) a * z = 1 := by linear_combination -h
    rw [h', norm_one] at hd
    exact lt_irrefl _ hd
  unfold mob
  rw [norm_div, div_lt_one (norm_pos_iff.2 hne), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im] at ha2 hz2 ⊢
  nlinarith [mul_pos (sub_pos.2 ha2) (sub_pos.2 hz2)]
