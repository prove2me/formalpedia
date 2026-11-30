-- Prove2me | solution 1 for SubAddEnt.condExpExceptCoord_mul_log_ge_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:15:00.690052+00:00
-- url     : https://prove2.me/submissions/d2ef2192-f3bf-44a5-9ba3-60ad1b4d2851

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω)
    (hf_nn_slice : ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y))
    (hf_slice_int : Integrable (fun y => f (Function.update x i y)) (μs i))
    (hf_log_slice_int : Integrable (fun y => f (Function.update x i y) *
                                          log (f (Function.update x i y))) (μs i)) :
    condExpExceptCoord (μs := μs) i f x * log (condExpExceptCoord (μs := μs) i f x) ≤
    condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x := by
  unfold condExpExceptCoord
  -- Apply Jensen's inequality for convex φ(t) = t * log(t) on [0, ∞)
  set g := fun y => f (Function.update x i y)
  -- We need: (∫ g dμ) * log(∫ g dμ) ≤ ∫ (g * log g) dμ
  have hφ_convex : ConvexOn ℝ (Ici 0) (fun t => t * log t) := Real.convexOn_mul_log
  have hcont : ContinuousOn (fun t => t * log t) (Ici 0) :=
    Real.continuous_mul_log.continuousOn
  have hclosed : IsClosed (Ici (0 : ℝ)) := isClosed_Ici
  -- Need to show g maps into [0, ∞) a.e.
  have hmem : ∀ᵐ y ∂(μs i), g y ∈ Ici (0 : ℝ) := hf_nn_slice
  exact hφ_convex.map_integral_le hcont hclosed hmem hf_slice_int hf_log_slice_int
end SubAddEnt
