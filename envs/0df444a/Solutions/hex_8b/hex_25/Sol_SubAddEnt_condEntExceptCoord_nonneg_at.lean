-- Prove2me | solution 1 for SubAddEnt.condEntExceptCoord_nonneg_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:20:27.22214+00:00
-- url     : https://prove2.me/submissions/5b635638-a7ec-4aad-8008-3e0cbe0b28d2

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Theorems.hex_6f.hex_7a.Thm_SubAddEnt_condExpExceptCoord_mul_log_ge_at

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
    0 ≤ condEntExceptCoord (μs := μs) i f x := by
  unfold condEntExceptCoord
  have h := condExpExceptCoord_mul_log_ge_at i f x hf_nn_slice hf_slice_int hf_log_slice_int
  linarith
end SubAddEnt
