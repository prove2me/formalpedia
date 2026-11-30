-- Prove2me | solution 1 for differentiableAt_mob
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:25:43.232933+00:00
-- url     : https://prove2.me/submissions/1e7a4fe0-672e-4148-bc1b-f93b7e5a7d75

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem solution {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (mob a) z := by
  have hd : ‖(starRingEnd ℂ) a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
  have hne : 1 - (starRingEnd ℂ) a * z ≠ 0 := by
    intro h
    have h' : (starRingEnd ℂ) a * z = 1 := by linear_combination -h
    rw [h', norm_one] at hd
    exact lt_irrefl _ hd
  unfold mob
  exact (differentiableAt_id.sub_const a).div (differentiableAt_const _ |>.sub (differentiableAt_const _ |>.mul differentiableAt_id)) hne
