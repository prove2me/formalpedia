-- Prove2me | solution 2 for mob_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:19.43218+00:00
-- url     : https://prove2.me/submissions/dc51a5f0-e7a6-4b92-b3e2-c8437fc63543

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8f.hex_b3.Thm_mob_denom_ne_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric
theorem _root_.solution {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob a z = 0 ↔ z = a := by
  constructor
  · intro h
    have hd := mob_denom_ne_zero ha hz
    unfold mob at h
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hd
  · rintro rfl; simp
