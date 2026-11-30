-- Prove2me | solution 1 for Auto.integrable_bilinIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:31:26.44412+00:00
-- url     : https://prove2.me/submissions/0bc157ee-a544-4165-b88b-8e1a0cbff4c1

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_de.hex_51.Thm_Auto_integrable_quadruple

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
    (hf : ∀ n, MemLp (f n) 4 μ) (n n' : Fin N) :
    Integrable (fun x ↦ ∑ m, f m x * f n x * conj (f m x * f n' x)) μ :=
  integrable_finsetSum _ fun m _ ↦ integrable_quadruple hf m n m n'
end Auto
