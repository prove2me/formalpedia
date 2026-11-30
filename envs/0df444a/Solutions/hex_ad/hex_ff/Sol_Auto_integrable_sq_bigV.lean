-- Prove2me | solution 1 for Auto.integrable_sq_bigV
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:28:06.31314+00:00
-- url     : https://prove2.me/submissions/db0eb759-c1ee-4111-be4d-1dea019c53df

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_ed.hex_91.Thm_Auto_integrable_rowSum_mul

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
    (hf : ∀ n, MemLp (f n) 4 μ) : Integrable (fun x ↦ bigV f x ^ 2) μ := by
  have hx : ∀ x : α, bigV f x ^ 2 = ∑ i, ∑ j, rowSum f i x * rowSum f j x := by
    intro x
    rw [bigV, sq, Finset.sum_mul_sum]
  rw [funext hx]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_rowSum_mul hf i j
end Auto
