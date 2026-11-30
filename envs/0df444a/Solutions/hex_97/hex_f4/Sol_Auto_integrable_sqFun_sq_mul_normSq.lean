-- Prove2me | solution 1 for Auto.integrable_sqFun_sq_mul_normSq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:56:44.665489+00:00
-- url     : https://prove2.me/submissions/9cbe8a64-7184-4e3e-a1fa-7d93a38d3bf9

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_c6.hex_37.Thm_Auto_memLp_sqFun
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
    {g : α → ℂ} (hf : ∀ n, MemLp (f n) 4 μ) (hg : MemLp g 4 μ) :
    Integrable (fun x ↦ sqFun f x ^ 2 * ‖g x‖ ^ 2) μ := by
  have hS := memLp_sqFun hf
  have hFm : MemLp (fun x ↦ sqFun f x ^ 2) 2 μ := by
    have h : MemLp (fun x ↦ sqFun f x * sqFun f x) 2 μ := hS.mul hS
    simpa [sq] using h
  have hGm : MemLp (fun x ↦ ‖g x‖ ^ 2) 2 μ := by
    have h : MemLp (fun x ↦ ‖g x‖ * ‖g x‖) 2 μ := (hg.norm).mul (hg.norm)
    simpa [sq] using h
  exact hFm.integrable_mul hGm
end Auto
