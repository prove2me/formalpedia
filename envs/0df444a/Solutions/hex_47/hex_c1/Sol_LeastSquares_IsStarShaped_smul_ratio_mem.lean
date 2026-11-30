-- Prove2me | solution 1 for LeastSquares.IsStarShaped.smul_ratio_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:09:45.041187+00:00
-- url     : https://prove2.me/submissions/ca824239-4107-4cc3-9653-c7650f3b1291

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_fd.hex_ab.Thm_LeastSquares_IsStarShaped_smul_mem
import Theorems.hex_8d.hex_63.Thm_LeastSquares_ratio_nonneg
import Theorems.hex_38.hex_52.Thm_LeastSquares_ratio_le_one

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
namespace IsStarShaped
theorem _root_.solution {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {h : X → ℝ} (hh : h ∈ H) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t) :
    (δ / t) • h ∈ H :=
  hH.smul_mem hh (ratio_nonneg hδ ht) (ratio_le_one hδt ht)
end IsStarShaped
end LeastSquares
