-- Prove2me | solution 1 for Auto.nrm2_le_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:54:26.777456+00:00
-- url     : https://prove2.me/submissions/6a56b7d4-1a05-443d-8f0d-1c8c417103a5

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_dc.hex_10.Thm_Auto_nrm2_nonneg
public import Theorems.hex_c8.hex_6d.Thm_Auto_nrm2_sq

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
theorem _root_.solution {μ : Measure α} {h : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : (∫ x, h x ^ 2 ∂μ) ≤ C ^ 2) : nrm2 μ h ≤ C := by
  have h1 : nrm2 μ h ^ 2 ≤ C ^ 2 := by rw [nrm2_sq]; exact hle
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (nrm2_nonneg μ h), Real.sqrt_sq hC] at h2
end Auto
