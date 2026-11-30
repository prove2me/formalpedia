-- Prove2me | solution 1 for Auto.integrable_sq_bigH_term
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:37:22.631327+00:00
-- url     : https://prove2.me/submissions/fc9035b1-ff71-470a-be6b-300c00e5127b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_3a.hex_a9.Thm_Auto_integrable_bigH_mul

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
    (hf : ∀ n, MemLp (f n) 4 μ) (i j : Fin N) :
    Integrable (fun x ↦ ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 *
      (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x))).re) μ :=
  ((integrable_bigH_mul hf i j).re).const_mul _
end Auto
