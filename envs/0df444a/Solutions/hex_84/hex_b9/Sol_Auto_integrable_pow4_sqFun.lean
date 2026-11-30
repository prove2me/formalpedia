-- Prove2me | solution 1 for Auto.integrable_pow4_sqFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:06:18.635871+00:00
-- url     : https://prove2.me/submissions/b1082da3-2580-4a5e-b70f-285f6787b722

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_ba.hex_06.Thm_Auto_sqFun_nonneg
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
    (hf : ∀ n, MemLp (f n) 4 μ) : Integrable (fun x ↦ (sqFun f x ^ 2) ^ 2) μ := by
  have h := (memLp_sqFun hf).integrable_norm_pow (p := 4) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only []
  rw [Real.norm_of_nonneg (sqFun_nonneg f x)]
  ring
end Auto
