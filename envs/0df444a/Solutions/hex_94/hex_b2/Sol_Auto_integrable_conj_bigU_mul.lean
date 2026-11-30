-- Prove2me | solution 1 for Auto.integrable_conj_bigU_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:31:08.22768+00:00
-- url     : https://prove2.me/submissions/ab204af3-45b0-4dbc-a3bc-851bab1dac16

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_72.hex_a5.Thm_Auto_conj_bigU_eq
public import Theorems.hex_de.hex_51.Thm_Auto_integrable_quadruple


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
theorem _root_.solution (hf : ∀ n, MeasureTheory.MemLp (f n) 4 μ) (s : ℕ)
    (i j : Fin M) :
    MeasureTheory.Integrable
      (fun x ↦ conj (bigU f s x) * (f i x * conj (f j x))) μ := by
  have hx : ∀ x : α, conj (bigU f s x) * (f i x * conj (f j x))
      = ∑ a : Fin M, ∑ b : Fin M,
          (psi (((2:ℝ)⁻¹) ^ s * ((b : ℤ) - (a : ℤ))) : ℂ) *
            ((f b x * f i x) * conj (f a x * f j x)) := by
    intro x
    rw [conj_bigU_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul]
    ring
  rw [funext hx]
  exact MeasureTheory.integrable_finsetSum _ fun a _ ↦
    MeasureTheory.integrable_finsetSum _ fun b _ ↦
      (integrable_quadruple hf b i a j).const_mul _
end Auto
