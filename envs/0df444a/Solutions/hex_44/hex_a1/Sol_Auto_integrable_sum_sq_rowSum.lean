-- Prove2me | solution 1 for Auto.integrable_sum_sq_rowSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:27:39.460759+00:00
-- url     : https://prove2.me/submissions/c2c0b208-f29c-48d0-a4ee-67cd808cc2dd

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
    (hf : ∀ n, MemLp (f n) 4 μ) : Integrable (fun x ↦ ∑ i, rowSum f i x ^ 2) μ := by
  have hx : ∀ x : α, (∑ i, rowSum f i x ^ 2) = ∑ i, rowSum f i x * rowSum f i x :=
    fun x ↦ Finset.sum_congr rfl fun i _ ↦ sq (rowSum f i x)
  rw [funext hx]
  exact integrable_finsetSum _ fun i _ ↦ integrable_rowSum_mul hf i i
end Auto
