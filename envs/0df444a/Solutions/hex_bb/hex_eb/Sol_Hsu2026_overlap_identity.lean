-- Prove2me | solution 1 for Hsu2026.overlap_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:28:07.952656+00:00
-- url     : https://prove2.me/submissions/2808bb9f-7624-47ef-8319-dfaa1feb52db

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

theorem solution {n : ℕ} {p q : Fin n → ℝ} (hp : IsProbRow p) (hq : IsProbRow q) :
    l1norm (p - q) = 2 * (1 - overlap p q) := by
  have key : ∀ j, |(p - q) j| = p j + q j - 2 * min (p j) (q j) := by
    intro j
    simp only [Pi.sub_apply]
    rcases le_total (p j) (q j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold l1norm overlap
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]
  ring

