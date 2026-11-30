-- Prove2me | solution 1 for Auto.nrm4_sq_le_nrm2_bigH
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:12:24.582706+00:00
-- url     : https://prove2.me/submissions/9e1eb1f9-9fa2-4e8d-b0c8-6e0c40664bc4

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_4a.hex_60.Thm_Auto_integrable_sq_bigH
public import Theorems.hex_2e.hex_bb.Thm_Auto_nrm2_add_le
public import Theorems.hex_6b.hex_b9.Thm_Auto_nrm2_normSq_eq
public import Theorems.hex_8d.hex_c6.Thm_Auto_nrm2_sqFun_eq
public import Theorems.hex_84.hex_b9.Thm_Auto_integrable_pow4_sqFun
public import Theorems.hex_14.hex_5f.Thm_Auto_integrable_sqFun_sq_mul_bigH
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
    (hf : ∀ n, MemLp (f n) 4 μ) :
    nrm4 μ (fun x ↦ ∑ n, f n x) ^ 2 ≤ nrmS μ f ^ 2 + nrm2 μ (bigH f) := by
  have hpt : ∀ x : α, ‖∑ n, f n x‖ ^ 2 = sqFun f x ^ 2 + bigH f x := by
    intro x
    unfold bigH
    ring
  have h1 : nrm2 μ (fun x ↦ ‖∑ n, f n x‖ ^ 2)
      = nrm2 μ (fun x ↦ sqFun f x ^ 2 + bigH f x) := by
    unfold nrm2
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only []
      rw [hpt x])
  rw [← nrm2_normSq_eq, h1]
  refine (nrm2_add_le (integrable_pow4_sqFun hf) (integrable_sq_bigH hf)
    (integrable_sqFun_sq_mul_bigH hf)).trans ?_
  rw [nrm2_sqFun_eq]
end Auto
