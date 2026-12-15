-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_seven
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T09:13:55.331279+00:00
-- url     : https://prove2.me/submissions/4dfba4c9-aa26-47af-b649-efb61ce49557
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_24.hex_67.Thm_OAI_NumberTheory_Transcendence_MixedTate_RiemannZetaValues_irrational_odd

open OAI.NumberTheory.Transcendence.MixedTate in
theorem solution : ∃ x, Irrational x ∧ riemannZeta 7 = x := by
  have h := RiemannZetaValues.irrational_odd 3 (by decide)
  norm_num at h
  exact h
