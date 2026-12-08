-- Prove2me | solution 1 for Helfgott.weaken_136_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T11:25:34.607021+00:00
-- url     : https://prove2.me/submissions/f4b742ca-1acc-486c-8a34-acf6e3af5b2e

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius
set_option autoImplicit false
noncomputable section

theorem solution {G G' l L : ℝ} (hG' : 0 ≤ G') (hL : 0 < L + Helfgott.cE)
    (h : G ≤ (l + 1.36) / (L + Helfgott.cE) * G') : G ≤ (l + 2) / (L + Helfgott.cE) * G' := by
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hG')
  exact div_le_div_of_nonneg_right (by linarith) hL.le
