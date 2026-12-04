-- Prove2me | solution 1 for LefebvreLemmas.ineq_imo1964_p2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:39:03.784694+00:00
-- url     : https://prove2.me/submissions/40945a5c-9f1b-44f9-a7d4-b774553f8bf5

import Mathlib
set_option autoImplicit false
theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ^ 2 * (b + c - a) + b ^ 2 * (c + a - b) + c ^ 2 * (a + b - c) ≤ 3 * a * b * c := by
  rcases le_total b a with hba | hab
  · rcases le_total c b with hcb | hbc
    · have hstep0 : c ≤ b := by linarith
      have hstep1 : b ≤ a := by linarith
      rw [← sub_nonneg]
      obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
      obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
      ring_nf
      positivity
    · rcases le_total c a with hca | hac
      · have hstep0 : b ≤ c := by linarith
        have hstep1 : c ≤ a := by linarith
        rw [← sub_nonneg]
        obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
        obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
        ring_nf
        positivity
      · have hstep0 : b ≤ a := by linarith
        have hstep1 : a ≤ c := by linarith
        rw [← sub_nonneg]
        obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
        obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
        ring_nf
        positivity
  · rcases le_total c a with hca | hac
    · have hstep0 : c ≤ a := by linarith
      have hstep1 : a ≤ b := by linarith
      rw [← sub_nonneg]
      obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
      obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
      ring_nf
      positivity
    · rcases le_total c b with hcb | hbc
      · have hstep0 : a ≤ c := by linarith
        have hstep1 : c ≤ b := by linarith
        rw [← sub_nonneg]
        obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
        obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
        ring_nf
        positivity
      · have hstep0 : a ≤ b := by linarith
        have hstep1 : b ≤ c := by linarith
        rw [← sub_nonneg]
        obtain ⟨u0, hu0, rfl⟩ := exists_nonneg_add_of_le hstep0
        obtain ⟨u1, hu1, rfl⟩ := exists_nonneg_add_of_le hstep1
        ring_nf
        positivity
