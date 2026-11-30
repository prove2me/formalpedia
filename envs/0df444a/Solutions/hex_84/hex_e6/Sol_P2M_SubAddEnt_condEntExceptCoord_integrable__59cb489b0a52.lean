-- Prove2me | solution 1 for P2M_SubAddEnt_condEntExceptCoord_integrable__59cb489b0a52
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:21:23.940496+00:00
-- url     : https://prove2.me/submissions/a272cdcd-ace3-4d54-8249-adedace071a0

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Theorems.hex_62.hex_65.Thm_SubAddEnt_condExpExceptCoord_integrable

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
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ)
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) μˢ) :
    Integrable (condEntExceptCoord (μs := μs) i f) μˢ := by
  unfold condEntExceptCoord
  apply Integrable.sub
  · -- E^{(i)}[f log f] is integrable
    exact condExpExceptCoord_integrable i (fun z => f z * log (f z)) hf_log_int
  · -- E^{(i)}[f] * log(E^{(i)}[f]) is integrable
    exact hEf_log_int
end SubAddEnt
