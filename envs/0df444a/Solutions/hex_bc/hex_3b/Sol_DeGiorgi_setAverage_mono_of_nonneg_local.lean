-- Prove2me | solution 1 for DeGiorgi.setAverage_mono_of_nonneg_local
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:13.027857+00:00
-- url     : https://prove2.me/submissions/7ff90eb2-4c3a-4805-8811-8b6835b06b41

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {f g : E → ℝ} {s : Set E}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hg_int : IntegrableOn g s volume)
    (hfg : ∀ᵐ x ∂(volume.restrict s), f x ≤ g x) :
    (⨍ x in s, f x ∂volume) ≤ ⨍ x in s, g x ∂volume := by
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · exact integral_mono_of_nonneg (Filter.Eventually.of_forall hf_nonneg) hg_int hfg
  · positivity
end DeGiorgi
