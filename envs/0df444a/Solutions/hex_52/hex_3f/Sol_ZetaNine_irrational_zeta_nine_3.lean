-- Prove2me | solution 3 for ZetaNine.irrational_zeta_nine
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:23:55.523824+00:00
-- url     : https://prove2.me/submissions/760fa7d5-603a-4b3f-b24c-2c7904f7154a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_0c.hex_59.Thm_OAI_NumberTheory_Transcendence_MixedTate_RiemannZetaValues_irrational_nine

theorem solution :
    Irrational ((riemannZeta (9 : ℂ)).re) := by
  obtain ⟨x, hx, h⟩ := OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_nine
  rw [h, Complex.ofReal_re]
  exact hx
