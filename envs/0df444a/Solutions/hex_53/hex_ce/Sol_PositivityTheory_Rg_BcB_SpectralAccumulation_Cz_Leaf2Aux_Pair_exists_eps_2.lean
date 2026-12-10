-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair.exists_eps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:21:55.787662+00:00
-- url     : https://prove2.me/submissions/f5c0b87c-815c-4d73-8fb9-45e08ddd4edc

import Mathlib
set_option autoImplicit false
theorem solution (a : ℕ → ℝ) (N : ℕ) (h : ∀ r, 0 < r → r < N → 0 < a r) :
    ∃ ε > 0, ∀ r, 0 < r → r < N → ε < a r := by
  classical
  let S : Finset ℕ := (Finset.range N).filter (fun r => 0 < r)
  by_cases hS : S.Nonempty
  · obtain ⟨m, hm, hmin⟩ := S.exists_min_image a hS
    have hm' : 0 < m ∧ m < N := by
      simp only [S, Finset.mem_filter, Finset.mem_range] at hm; exact ⟨hm.2, hm.1⟩
    refine ⟨a m / 2, by linarith [h m hm'.1 hm'.2], fun r hr hrN => ?_⟩
    have := hmin r (by simp [S, hr, hrN])
    linarith [h m hm'.1 hm'.2]
  · exact ⟨1, one_pos, fun r hr hrN => absurd ⟨r, by simp [S, hr, hrN]⟩ hS⟩
