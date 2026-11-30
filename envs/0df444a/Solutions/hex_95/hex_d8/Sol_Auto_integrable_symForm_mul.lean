-- Prove2me | solution 1 for Auto.integrable_symForm_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:15:12.245815+00:00
-- url     : https://prove2.me/submissions/b636044a-09c5-47b9-a010-0bd26bef0033

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_cf.hex_56.Thm_Auto_abs_symForm_le
public import Theorems.hex_6a.hex_22.Thm_P2M_Auto_integrable_norm_mul__e11ffd23dd46
public import Theorems.hex_81.hex_49.Thm_Auto_aestronglyMeasurable_symForm

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j k l : Fin N) :
    Integrable (fun x ↦ symForm f i j x * symForm f k l x) μ := by
  refine Integrable.mono' (integrable_norm_mul₄ hf i j k l)
    ((aestronglyMeasurable_symForm hf i j).mul (aestronglyMeasurable_symForm hf k l))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_symForm_le f i j x) (abs_symForm_le f k l x) (abs_nonneg _)
    (by positivity)
end Auto
