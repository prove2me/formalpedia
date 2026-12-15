-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_eleven
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T09:13:55.069257+00:00
-- url     : https://prove2.me/submissions/96177049-db65-4c8d-a387-15cd7d66c9ea
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_24.hex_67.Thm_OAI_NumberTheory_Transcendence_MixedTate_RiemannZetaValues_irrational_odd

open OAI.NumberTheory.Transcendence.MixedTate in
theorem solution : ∃ x, Irrational x ∧ riemannZeta 11 = x := by
  have h := RiemannZetaValues.irrational_odd 5 (by decide)
  norm_num at h
  exact h
