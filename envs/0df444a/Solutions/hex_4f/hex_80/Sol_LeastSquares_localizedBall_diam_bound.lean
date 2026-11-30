-- Prove2me | solution 1 for LeastSquares.localizedBall_diam_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:57.157293+00:00
-- url     : https://prove2.me/submissions/84005c61-7a76-40c4-8a43-a5a3c36b04c3

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_d8.hex_aa.Thm_LeastSquares_empiricalNorm_sub_le

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (hg₁ : g₁ ∈ localizedBall H δ x) (hg₂ : g₂ ∈ localizedBall H δ x) :
    empiricalDist n x g₁ g₂ ≤ 2 * δ := by
  -- g₁ ∈ B_n(δ) means ‖g₁‖_n ≤ δ
  -- g₂ ∈ B_n(δ) means ‖g₂‖_n ≤ δ
  have hg₁_norm : empiricalNorm n (fun i => g₁ (x i)) ≤ δ := hg₁.2
  have hg₂_norm : empiricalNorm n (fun i => g₂ (x i)) ≤ δ := hg₂.2
  -- By triangle inequality: ‖g₁ - g₂‖_n ≤ ‖g₁‖_n + ‖g₂‖_n ≤ 2δ
  unfold empiricalDist
  calc empiricalNorm n (fun i => g₁ (x i) - g₂ (x i))
      ≤ empiricalNorm n (fun i => g₁ (x i)) + empiricalNorm n (fun i => g₂ (x i)) :=
        empiricalNorm_sub_le n (fun i => g₁ (x i)) (fun i => g₂ (x i))
    _ ≤ δ + δ := add_le_add hg₁_norm hg₂_norm
    _ = 2 * δ := by ring
end LeastSquares
