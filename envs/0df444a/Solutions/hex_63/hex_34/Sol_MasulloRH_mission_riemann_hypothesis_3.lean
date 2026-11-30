-- Prove2me | solution 3 for MasulloRH.mission_riemann_hypothesis
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-26T19:27:38.005488+00:00
-- url     : https://prove2.me/submissions/b8d16152-c187-49b8-b529-8fa4a754e857
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_83.hex_58.Thm_MasulloRH_riemannHypothesis_iff_expanding_fixed_gaussian_windows
import Theorems.hex_10.hex_eb.Thm_MasulloRH_fixed_gaussian_cofinal_tests_iff_each_window
import Theorems.hex_e3.hex_99.Thm_MasulloRH_fixed_gaussian_approximation_on_remaining_windows
import Theorems.hex_7a.hex_32.Thm_riemannHypothesis_iff_zeros_in_strip_on_line

theorem solution :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  have hRH := MasulloRH.riemannHypothesis_iff_expanding_fixed_gaussian_windows.2
      (MasulloRH.fixed_gaussian_cofinal_tests_iff_each_window.2
        MasulloRH.fixed_gaussian_approximation_on_remaining_windows)
  intro s hl hr hz
  exact riemannHypothesis_iff_zeros_in_strip_on_line.mp hRH s hz hl hr
