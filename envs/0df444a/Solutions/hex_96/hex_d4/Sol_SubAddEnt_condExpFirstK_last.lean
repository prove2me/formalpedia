-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:35.61428+00:00
-- url     : https://prove2.me/submissions/9b49d20e-1d21-41ca-b0e3-773007e68d34

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    condExpFirstK (μs := μs) (Fin.last n) f x = f x := by
  unfold condExpFirstK
  -- When k = Fin.last n (value = n), the condition j.val < n is true for all j : Fin n
  have h : ∀ y : Fin n → Ω, f (fun j => if j.val < (Fin.last n).val then x j else y j) = f x := by
    intro y
    congr 1 with j
    simp only [Fin.val_last, j.isLt, ↓reduceIte]
  simp only [h, integral_const, probReal_univ, smul_eq_mul, one_mul]
end SubAddEnt
