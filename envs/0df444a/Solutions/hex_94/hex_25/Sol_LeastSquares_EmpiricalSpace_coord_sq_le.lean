-- Prove2me | solution 1 for LeastSquares.EmpiricalSpace.coord_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:06.92934+00:00
-- url     : https://prove2.me/submissions/30d544e5-6a5e-4788-b557-4eb439d7aafb

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
namespace EmpiricalSpace
theorem _root_.solution (n : ℕ) (i : Fin n) (v : EmpiricalSpace n) :
    (v i)^2 ≤ n * (empiricalNorm n v)^2 := by
  have hn_pos : 0 < n := Fin.pos i
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
  unfold empiricalNorm
  rw [sq_sqrt (by positivity : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, (v j)^2)]
  have h_single : (v i : ℝ)^2 ≤ ∑ j : Fin n, (v j : ℝ)^2 := by
    exact Finset.single_le_sum (f := fun j => (v j : ℝ)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc (v i)^2 ≤ ∑ j : Fin n, (v j)^2 := h_single
    _ = n * ((n : ℝ)⁻¹ * ∑ j : Fin n, (v j)^2) := by field_simp
end EmpiricalSpace
end LeastSquares
