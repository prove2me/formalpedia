-- Prove2me | solution 1 for Auto.integrable_normSq_mul_normSq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:03:04.283813+00:00
-- url     : https://prove2.me/submissions/5a198812-cf99-4eee-bbe1-75a06d7bd86c

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_6a.hex_22.Thm_P2M_Auto_integrable_norm_mul__e11ffd23dd46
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
    (hf : ∀ n, MemLp (f n) 4 μ) (m j : Fin N) :
    Integrable (fun x ↦ ‖f m x‖ ^ 2 * ‖f j x‖ ^ 2) μ := by
  have h := integrable_norm_mul₄ hf m m j j
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only []
  ring
end Auto
