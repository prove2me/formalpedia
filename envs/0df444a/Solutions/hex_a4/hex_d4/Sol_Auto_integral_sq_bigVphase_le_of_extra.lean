-- Prove2me | solution 1 for Auto.integral_sq_bigVphase_le_of_extra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:24:13.488556+00:00
-- url     : https://prove2.me/submissions/334caba7-759a-43da-9bfb-d6a21fe6b9f3

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_3a.hex_0e.Thm_Auto_norm_eZ
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_42.hex_54.Thm_Auto_orderedSuperorthogonal_phaseChange
public import Theorems.hex_d0.hex_d9.Thm_Auto_sqFun_phaseChange
public import Theorems.hex_65.hex_d5.Thm_Auto_corollary_2_3
public import Theorems.hex_8d.hex_a5.Thm_Auto_extraCancellation_phaseChange
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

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
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) (θ : ℝ) :
    ∫ x, bigVphase f θ x ^ 2 ∂μ ≤ 4 * pow4S μ f := by
  have hc : ∀ n : Fin N, ‖eZ (n : ℤ) θ‖ = 1 := fun n ↦ norm_eZ _ _
  have h := corollary_2_3 (orderedSuperorthogonal_phaseChange hf (fun n ↦ eZ (n : ℤ) θ))
    (extraCancellation_phaseChange h29 (fun n ↦ eZ (n : ℤ) θ) hc)
  have hS : pow4S μ (phaseChange f (fun n ↦ eZ (n : ℤ) θ)) = pow4S μ f := by
    unfold pow4S
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only []
      rw [sqFun_phaseChange f (fun n ↦ eZ (n : ℤ) θ) hc x])
  rw [hS] at h
  exact h
end Auto
