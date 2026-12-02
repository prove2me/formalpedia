-- Prove2me | solution 1 for SquareMaximality.Rectangle.Bulk.eventually_log_tauRect_square_per_area_between
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:20:15.497251+00:00
-- url     : https://prove2.me/submissions/3f280a52-d92f-44f0-9b63-abb3249f527e

import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Mathlib.Analysis.SumIntegralComparisons
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Theorems.hex_79.hex_05.Thm_SquareMaximality_Rectangle_Bulk_eventually_abs_log_tauRect_square_per_area_sub_entropy_lt

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Bulk
open Filter Set MeasureTheory
open scoped Topology Interval
open Concrete Kernel Trapezoid Product
noncomputable section
namespace SquareMaximality.Rectangle.Bulk
theorem _root_.solution
    (hMatrixTree : RectangleCofactorInput) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ n in atTop,
      squareLatticeEntropy - eps <
          Real.log (tauRect (n + 1) (n + 1) : ℝ) /
            (((n + 1 : ℕ) : ℝ) ^ 2) ∧
      Real.log (tauRect (n + 1) (n + 1) : ℝ) /
            (((n + 1 : ℕ) : ℝ) ^ 2) <
          squareLatticeEntropy + eps := by
  filter_upwards
      [eventually_abs_log_tauRect_square_per_area_sub_entropy_lt hMatrixTree heps]
      with n hn
  rw [abs_lt] at hn
  constructor <;> linarith
end SquareMaximality.Rectangle.Bulk
