-- Prove2me | solution 1 for P2M_Auto_integrable_norm_mul__e11ffd23dd46
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:18:12.233565+00:00
-- url     : https://prove2.me/submissions/ba089b0d-8877-4fb5-a9fa-269ad441ebe7

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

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
    Integrable (fun x ↦ ‖f i x‖ * ‖f j x‖ * (‖f k x‖ * ‖f l x‖)) μ := by
  have h1 : MemLp (fun x ↦ ‖f i x‖ * ‖f j x‖) 2 μ := ((hf j).norm).mul ((hf i).norm)
  have h2 : MemLp (fun x ↦ ‖f k x‖ * ‖f l x‖) 2 μ := ((hf l).norm).mul ((hf k).norm)
  exact h1.integrable_mul h2
end Auto
