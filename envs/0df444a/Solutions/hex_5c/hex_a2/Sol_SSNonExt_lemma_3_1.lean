-- Prove2me | solution 1 for SSNonExt.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:56:11.278054+00:00
-- url     : https://prove2.me/submissions/bbff8f25-1c31-4eec-ac76-26d659c8c596

import Mathlib
import Definitions.hex_d1.hex_6a.Def_SSNonExt_scheme

open SSNonExt

theorem solution (b : ℕ) (hb : 2 ≤ b) (α : V b) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∀ (m : V b) (k : Key b), rec α (F m k) (G α m k) = m := by
  have two : (2 : V b) = 0 := CharP.cast_eq_zero (V b) 2
  have h1 : α + 1 ≠ 0 := by
    intro h
    apply hα1
    have : α = -1 := eq_neg_of_add_eq_zero_left h
    rw [this, neg_eq_iff_add_eq_zero, one_add_one_eq_two, two]
  rintro m ⟨_ | _ | _, i⟩
  · show i + m + i = m
    linear_combination i * two
  · show α * i + m + α * i = m
    linear_combination α * i * two
  · show (α * (i + m) + (α * i + m)) / (α + 1) = m
    rw [div_eq_iff h1]
    linear_combination α * i * two
