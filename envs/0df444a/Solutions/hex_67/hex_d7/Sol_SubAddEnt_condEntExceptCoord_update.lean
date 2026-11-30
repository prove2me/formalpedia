-- Prove2me | solution 1 for SubAddEnt.condEntExceptCoord_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:24.800066+00:00
-- url     : https://prove2.me/submissions/b9701655-85f9-4b46-a854-a1e2fefc0fa5

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Theorems.hex_f3.hex_20.Thm_condExpExceptCoord_update


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
omit [∀ (i : Fin n), IsProbabilityMeasure (μs i)]
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (x : Fin n → Ω) (y : Ω) :
    condEntExceptCoord (μs := μs) i f (Function.update x i y) =
    condEntExceptCoord (μs := μs) i f x := by
  unfold condEntExceptCoord
  rw [condExpExceptCoord_update, condExpExceptCoord_update]
end SubAddEnt
