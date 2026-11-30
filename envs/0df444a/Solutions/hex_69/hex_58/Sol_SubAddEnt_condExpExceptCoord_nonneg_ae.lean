-- Prove2me | solution 1 for SubAddEnt.condExpExceptCoord_nonneg_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:12.368378+00:00
-- url     : https://prove2.me/submissions/12ec0768-5cc3-4712-b84f-2772f70c290c

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Theorems.hex_a9.hex_81.Thm_SubAddEnt_ae_nonneg_slice_of_ae_nonneg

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
    (hf_nn : 0 ≤ᵐ[μˢ] f) :
    0 ≤ᵐ[μˢ] condExpExceptCoord (μs := μs) i f := by
  have hslice_nn := ae_nonneg_slice_of_ae_nonneg i f hf_nn
  filter_upwards [hslice_nn] with x hx
  exact integral_nonneg_of_ae hx
end SubAddEnt
