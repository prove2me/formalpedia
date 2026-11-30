-- Prove2me | solution 1 for dirichlet_zero_free_bound
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:17:27.022183+00:00
-- url     : https://prove2.me/submissions/a49d88d6-b6f2-4b24-bacd-31236a800a6f

import Mathlib
import Theorems.hex_12.hex_ce.Thm_GRH_dirichlet_zero_free_bound
theorem solution {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (0.8749570696 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  GRH.dirichlet_zero_free_bound χ (by norm_num at hs ⊢; linarith) hpole
