-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:47:45.639147+00:00
-- url     : https://prove2.me/submissions/348e8246-f7ca-4307-8847-0b6b22583e65

import Theorems.hex_50.hex_e3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra0
import Theorems.hex_13.hex_27.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra1
import Theorems.hex_a2.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra2
import Theorems.hex_12.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra3
import Theorems.hex_4e.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra4
import Theorems.hex_d0.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra5
import Theorems.hex_62.hex_ee.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra6
import Theorems.hex_76.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra7
import Theorems.hex_33.hex_17.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra8
import Theorems.hex_40.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra9
import Theorems.hex_f0.hex_6d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra10
import Theorems.hex_14.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra11
import Definitions.hex_81.hex_41.Def_HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13

set_option maxHeartbeats 0 in
theorem solution (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (57200 / 7531 : ℝ) * a + (1250 / 443 : ℝ) * b + (-475 / 443 : ℝ) * m + (-18035 / 7531 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-149450 / 22593 : ℝ) * a + (-1250 / 443 : ℝ) * b + (12500 / 1329 : ℝ) * m + (-67720 / 22593 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (250 / 17 : ℝ) * a + (-25 / 3 : ℝ) * m + (2 / 17 : ℝ)
      ·
        have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by first | assumption | linarith only [h1] | linarith
        have hq1 : 0 ≤ (57200 / 7531 : ℝ) * a + (1250 / 443 : ℝ) * b + (-475 / 443 : ℝ) * m + (-18035 / 7531 : ℝ) := by first | assumption | linarith only [hs1] | linarith
        have hq2 : 0 ≤ (-149450 / 22593 : ℝ) * a + (-1250 / 443 : ℝ) * b + (12500 / 1329 : ℝ) * m + (-67720 / 22593 : ℝ) := by first | assumption | linarith only [hs2] | linarith
        have hq3 : 0 ≤ (250 / 17 : ℝ) * a + (-25 / 3 : ℝ) * m + (2 / 17 : ℝ) := by first | assumption | linarith only [hs3] | linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ)
        ·
          by_cases hs6 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ)
          ·
            have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by first | assumption | linarith only [h1] | linarith
            have hq1 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ) := by first | assumption | linarith only [hs5] | linarith
            have hq3 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ) := by first | assumption | linarith only [hs6] | linarith
            exact tetra1 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs8 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
              have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith only [hs3] | linarith
              have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by first | assumption | linarith only [h4] | linarith
                have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by first | assumption | linarith only [hs10] | linarith
                have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs12 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith only [hs12] | linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                  have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith only [hs3] | linarith
                  have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith only [hs12] | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs15 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
          ·
            by_cases hs16 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
            ·
              have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by first | assumption | linarith only [h1] | linarith
              have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by first | assumption | linarith only [hs15] | linarith
              have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by first | assumption | linarith only [hs16] | linarith
              have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by first | assumption | linarith only [hs5] | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs18 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs20 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith only [hs20] | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs20] | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
            have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs24 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ)
      ·
        by_cases hs25 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ)
        ·
          have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by first | assumption | linarith only [h1] | linarith
          have hq1 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ) := by first | assumption | linarith only [hs24] | linarith
          have hq2 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ) := by first | assumption | linarith only [hs25] | linarith
          have hq3 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ) := by first | assumption | linarith only [hs2] | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs27 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
          ·
            by_cases hs28 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
            ·
              have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by first | assumption | linarith only [h1] | linarith
              have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by first | assumption | linarith only [hs27] | linarith
              have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by first | assumption | linarith only [hs28] | linarith
              have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by first | assumption | linarith only [hs25] | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs30 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
              ·
                by_cases hs31 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by first | assumption | linarith only [h4] | linarith
                  have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by first | assumption | linarith only [hs30] | linarith
                  have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by first | assumption | linarith only [hs31] | linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs33 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
                  ·
                    by_cases hs34 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                      have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith only [hs33] | linarith
                      have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith only [hs34] | linarith
                      exact tetra4 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs36 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                        have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs34] | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs38 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                          have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                          have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith only [hs38] | linarith
                          have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs34] | linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                          have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs31] | linarith
                          have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith only [hs28] | linarith
                          have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith only [hs38] | linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs31] | linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith only [hs28] | linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs42 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
                ·
                  by_cases hs43 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                    have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith only [hs42] | linarith
                    have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith only [hs43] | linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs45 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                      have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs43] | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs47 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                        have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith only [hs47] | linarith
                        have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs43] | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                        have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith only [hs28] | linarith
                        have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith only [hs47] | linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                  have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith only [hs28] | linarith
                  have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs51 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by first | assumption | linarith only [h4] | linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by first | assumption | linarith only [hs27] | linarith
              have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by first | assumption | linarith only [hs51] | linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs53 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
              ·
                by_cases hs54 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith only [hs53] | linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith only [hs54] | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs56 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs54] | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs58 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                      have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith only [hs58] | linarith
                      have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs54] | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                      have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs51] | linarith
                      have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith only [hs58] | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs61 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                ·
                  by_cases hs62 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs64 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                      have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith only [hs64] | linarith
                      have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                      have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs51] | linarith
                      have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith only [hs64] | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                  have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs51] | linarith
                  have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs68 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
        ·
          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
          have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by first | assumption | linarith only [hs24] | linarith
          have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by first | assumption | linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs70 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
          ·
            by_cases hs71 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by first | assumption | linarith only [h4] | linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by first | assumption | linarith only [hs70] | linarith
              have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by first | assumption | linarith only [hs68] | linarith
              have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by first | assumption | linarith only [hs71] | linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs73 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs75 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                ·
                  by_cases hs76 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs78 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                      have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith only [hs78] | linarith
                      have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                      have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs71] | linarith
                      have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith only [hs78] | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs81 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith only [hs81] | linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs71] | linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith only [hs81] | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs84 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
              have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith only [hs84] | linarith
              have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs86 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith only [hs86] | linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs88 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith only [hs88] | linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs90 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs90] | linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs92 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                      have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by first | assumption | linarith only [hs92] | linarith
                      have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by first | assumption | linarith only [hs84] | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs94 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                        have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by first | assumption | linarith only [hs24] | linarith
                        have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by first | assumption | linarith only [hs94] | linarith
                        have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by first | assumption | linarith only [hs92] | linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                        have hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ) := by first | assumption | linarith only [hs70] | linarith
                        have hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ) := by first | assumption | linarith only [hs88] | linarith
                        have hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ) := by first | assumption | linarith only [hs94] | linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs97 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ)
    ·
      by_cases hs98 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ)
      ·
        by_cases hs99 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ)
        ·
          have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by first | assumption | linarith only [h1] | linarith
          have hq1 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ) := by first | assumption | linarith only [hs97] | linarith
          have hq2 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ) := by first | assumption | linarith only [hs98] | linarith
          have hq3 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ) := by first | assumption | linarith only [hs99] | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs101 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
          ·
            by_cases hs102 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ)
            ·
              have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by first | assumption | linarith only [h1] | linarith
              have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by first | assumption | linarith only [hs101] | linarith
              have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by first | assumption | linarith only [hs102] | linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs104 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs106 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
                ·
                  by_cases hs107 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                    have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith only [hs106] | linarith
                    have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith only [hs107] | linarith
                    have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs109 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                      have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith only [hs109] | linarith
                      have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith only [hs107] | linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by first | assumption | linarith only [h11] | linarith
                      have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by first | assumption | linarith only [hs1] | linarith
                      have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by first | assumption | linarith only [hs109] | linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by first | assumption | linarith only [h11] | linarith
                  have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by first | assumption | linarith only [hs1] | linarith
                  have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by first | assumption | linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs113 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
            ·
              by_cases hs114 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs116 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith only [hs116] | linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                  have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith only [hs116] | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs119 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith only [hs119] | linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith only [hs119] | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs122 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
        ·
          by_cases hs123 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
          ·
            have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by first | assumption | linarith only [h1] | linarith
            have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by first | assumption | linarith only [hs122] | linarith
            have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by first | assumption | linarith only [hs123] | linarith
            have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by first | assumption | linarith only [hs98] | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs125 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
            ·
              by_cases hs126 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by first | assumption | linarith only [h4] | linarith
                have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by first | assumption | linarith only [hs125] | linarith
                have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by first | assumption | linarith only [hs126] | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs128 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith only [hs128] | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs128] | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs131 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith only [hs131] | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs131] | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs134 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by first | assumption | linarith only [h4] | linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by first | assumption | linarith only [hs122] | linarith
            have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by first | assumption | linarith only [hs134] | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs136 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
              have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith only [hs136] | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
              have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs136] | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs139 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
      ·
        by_cases hs140 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
        ·
          by_cases hs141 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ)
          ·
            have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by first | assumption | linarith only [h1] | linarith
            have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by first | assumption | linarith only [hs139] | linarith
            have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by first | assumption | linarith only [hs140] | linarith
            have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by first | assumption | linarith only [hs141] | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs143 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by first | assumption | linarith only [h4] | linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by first | assumption | linarith only [hs143] | linarith
              have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by first | assumption | linarith only [hs139] | linarith
              have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by first | assumption | linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs145 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
              ·
                by_cases hs146 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith only [hs145] | linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith only [hs146] | linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs148 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                    have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith only [hs148] | linarith
                    have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith only [hs146] | linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by first | assumption | linarith only [h11] | linarith
                    have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by first | assumption | linarith only [hs1] | linarith
                    have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by first | assumption | linarith only [hs148] | linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs151 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                  have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith only [hs151] | linarith
                  have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs153 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith only [hs153] | linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs155 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                      have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs155] | linarith
                      have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith only [hs140] | linarith
                      have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs157 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ)
                      ·
                        by_cases hs158 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                          have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by first | assumption | linarith only [hs157] | linarith
                          have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by first | assumption | linarith only [hs158] | linarith
                          have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by first | assumption | linarith only [hs145] | linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                          have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by first | assumption | linarith only [hs97] | linarith
                          have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by first | assumption | linarith
                          have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by first | assumption | linarith only [hs158] | linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by first | assumption | linarith only [h11] | linarith
                        have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by first | assumption | linarith only [hs157] | linarith
                        have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by first | assumption | linarith only [hs1] | linarith
                        have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by first | assumption | linarith only [hs151] | linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs162 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
          ·
            have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
            have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs164 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
              have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith only [hs164] | linarith
              have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs166 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith only [hs166] | linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith only [hs164] | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by first | assumption | linarith only [h11] | linarith
                have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by first | assumption | linarith only [hs1] | linarith
                have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by first | assumption | linarith only [hs166] | linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs169 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
        ·
          by_cases hs170 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by first | assumption | linarith only [h4] | linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by first | assumption | linarith only [hs169] | linarith
            have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by first | assumption | linarith only [hs139] | linarith
            have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by first | assumption | linarith only [hs170] | linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs172 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
            ·
              by_cases hs173 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith only [hs172] | linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith only [hs173] | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs173] | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs176 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs178 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith only [hs178] | linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                  have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs170] | linarith
                  have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith only [hs178] | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs181 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
          ·
            by_cases hs182 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
            ·
              by_cases hs183 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by first | assumption | linarith only [hs181] | linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by first | assumption | linarith only [hs182] | linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by first | assumption | linarith only [hs183] | linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith only [hs183] | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs186 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith only [hs186] | linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith only [hs182] | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by first | assumption | linarith only [h11] | linarith
                have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by first | assumption | linarith only [hs1] | linarith
                have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by first | assumption | linarith only [hs186] | linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs189 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
            ·
              by_cases hs190 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by first | assumption | linarith only [h5] | linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by first | assumption | linarith only [hs189] | linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by first | assumption | linarith only [hs190] | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs192 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith only [hs192] | linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs194 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith only [hs194] | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs196 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                      have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by first | assumption | linarith only [hs196] | linarith
                      have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by first | assumption | linarith only [hs181] | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs198 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                        have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by first | assumption | linarith only [hs97] | linarith
                        have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by first | assumption | linarith only [hs198] | linarith
                        have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by first | assumption | linarith only [hs196] | linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                        have hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ) := by first | assumption | linarith only [hs169] | linarith
                        have hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ) := by first | assumption | linarith only [hs192] | linarith
                        have hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ) := by first | assumption | linarith only [hs198] | linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs201 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by first | assumption | linarith only [hs201] | linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs203 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ)
                ·
                  by_cases hs204 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith only [h6] | linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by first | assumption | linarith only [hs203] | linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by first | assumption | linarith only [hs204] | linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs206 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ)
                    ·
                      by_cases hs207 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                        have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by first | assumption | linarith only [hs206] | linarith
                        have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by first | assumption | linarith only [hs207] | linarith
                        have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by first | assumption | linarith only [hs181] | linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs209 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                          have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by first | assumption | linarith only [hs97] | linarith
                          have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by first | assumption | linarith only [hs209] | linarith
                          have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by first | assumption | linarith only [hs207] | linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                          have hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ) := by first | assumption | linarith only [hs169] | linarith
                          have hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ) := by first | assumption | linarith only [hs201] | linarith
                          have hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ) := by first | assumption | linarith only [hs209] | linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by first | assumption | linarith only [h11] | linarith
                      have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by first | assumption | linarith only [hs206] | linarith
                      have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by first | assumption | linarith only [hs1] | linarith
                      have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by first | assumption | linarith only [hs189] | linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs213 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ)
                  ·
                    by_cases hs214 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                      have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by first | assumption | linarith only [hs213] | linarith
                      have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by first | assumption | linarith only [hs214] | linarith
                      have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by first | assumption | linarith only [hs181] | linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs216 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                        have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by first | assumption | linarith only [hs97] | linarith
                        have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by first | assumption | linarith only [hs216] | linarith
                        have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by first | assumption | linarith only [hs214] | linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by first | assumption | linarith only [h7] | linarith
                        have hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ) := by first | assumption | linarith only [hs169] | linarith
                        have hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ) := by first | assumption | linarith only [hs201] | linarith
                        have hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ) := by first | assumption | linarith only [hs216] | linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by first | assumption | linarith only [h11] | linarith
                    have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by first | assumption | linarith only [hs213] | linarith
                    have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by first | assumption | linarith only [hs1] | linarith
                    have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by first | assumption | linarith only [hs189] | linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
