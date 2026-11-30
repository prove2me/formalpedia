-- Prove2me | solution 1 for SubAddEnt.integral_condExpExceptCoord_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:15.149429+00:00
-- url     : https://prove2.me/submissions/9abfa486-80de-4967-b0db-64c47682e3a0

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Theorems.hex_ac.hex_7f.Thm_condExpExceptCoord_expectation


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    ∫ x, condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x ∂μˢ =
    ∫ x, f x * log (f x) ∂μˢ :=
  condExpExceptCoord_expectation i (fun z => f z * log (f z)) hf_log_int
end SubAddEnt
