-- Prove2me | solution 1 for Auto.integrable_sq_bigH
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:05:05.992264+00:00
-- url     : https://prove2.me/submissions/e77d83f6-5b74-4b40-b80f-1d18509acfa8

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_15.hex_28.Thm_Auto_sq_bigH_eq
public import Theorems.hex_71.hex_7a.Thm_Auto_integrable_sq_bigH_term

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
    (hf : ∀ n, MemLp (f n) 4 μ) : Integrable (fun x ↦ bigH f x ^ 2) μ := by
  rw [funext fun x ↦ sq_bigH_eq f x]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_sq_bigH_term hf i j
end Auto
