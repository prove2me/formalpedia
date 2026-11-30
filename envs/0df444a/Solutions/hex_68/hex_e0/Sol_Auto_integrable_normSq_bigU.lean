-- Prove2me | solution 1 for Auto.integrable_normSq_bigU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:56:40.130206+00:00
-- url     : https://prove2.me/submissions/d522d792-85aa-4dbd-ab52-817b0bd961bb

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_25.hex_f0.Thm_Auto_integrable_conj_bigU_mul_bigU
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}
namespace Auto
theorem _root_.solution (hf : ∀ n, MeasureTheory.MemLp (f n) 4 μ) (s : ℕ) :
    MeasureTheory.Integrable (fun x ↦ ‖bigU f s x‖ ^ 2) μ := by
  have h := (integrable_conj_bigU_mul_bigU hf s).re
  refine h.congr (MeasureTheory.ae_of_all _ fun x ↦ ?_)
  simp only []
  rw [mul_comm, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
end Auto
