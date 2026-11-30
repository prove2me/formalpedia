-- Prove2me | solution 1 for LeastSquares.smul_mem_localizedBall_of_starShaped
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:11.686814+00:00
-- url     : https://prove2.me/submissions/38057fd7-2582-4382-ae85-5debbec5af3a

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_ae.hex_ba.Thm_LeastSquares_empiricalNorm_smul_nonneg

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (H : Set (X → ℝ)) (δ t : ℝ)
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t) (x : Fin n → X) (hH : IsStarShaped H)
    (h : X → ℝ) (hh : h ∈ localizedBall H t x) :
    ((δ / t) • h) ∈ localizedBall H δ x := by
  constructor
  · -- (δ/t) • h ∈ H because H is star-shaped
    have hα_nonneg : 0 ≤ δ / t := div_nonneg (le_of_lt hδ) (le_of_lt ht)
    have hα_le_one : δ / t ≤ 1 := div_le_one_of_le₀ hδt (le_of_lt ht)
    exact hH.2 h hh.1 (δ / t) hα_nonneg hα_le_one
  · -- ‖(δ/t) • h‖_n ≤ δ
    have hα_nonneg : 0 ≤ δ / t := div_nonneg (le_of_lt hδ) (le_of_lt ht)
    -- Show the evaluation equals the scaled version
    have h_norm_eq : empiricalNorm n (fun i => ((δ / t) • h) (x i)) =
        empiricalNorm n ((δ / t) • (fun i => h (x i))) := rfl
    rw [h_norm_eq, empiricalNorm_smul_nonneg n (δ / t) hα_nonneg]
    calc (δ / t) * empiricalNorm n (fun i => h (x i))
        ≤ (δ / t) * t := by
          apply mul_le_mul_of_nonneg_left hh.2 hα_nonneg
      _ = δ := by field_simp
end LeastSquares
