-- Prove2me | solution 1 for mob_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:25:37.257124+00:00
-- url     : https://prove2.me/submissions/d25529a5-a7a9-4642-93d1-133c332c5a21

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem solution {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob a z = 0 ↔ z = a := by
  have hd : ‖(starRingEnd ℂ) a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
  have hne : 1 - (starRingEnd ℂ) a * z ≠ 0 := by
    intro h
    have h' : (starRingEnd ℂ) a * z = 1 := by linear_combination -h
    rw [h', norm_one] at hd
    exact lt_irrefl _ hd
  unfold mob
  rw [div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hne
  · intro h; exact Or.inl h
