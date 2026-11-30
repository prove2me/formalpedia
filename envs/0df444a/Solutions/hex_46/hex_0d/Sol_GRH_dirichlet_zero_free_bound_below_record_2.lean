-- Prove2me | solution 2 for GRH.dirichlet_zero_free_bound_below_record
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:17:27.710132+00:00
-- url     : https://prove2.me/submissions/08e8f7c8-ba51-408e-9e37-175ee6f10422

import Mathlib
import Theorems.hex_12.hex_ce.Thm_GRH_dirichlet_zero_free_bound
theorem solution {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) (hcap : s.re ≤ 0.8749570698) :
    DirichletCharacter.LFunction χ s ≠ 0 := GRH.dirichlet_zero_free_bound χ hs hpole
