-- Prove2me | solution 1 for Auto.conj_bigU_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:39:41.130314+00:00
-- url     : https://prove2.me/submissions/969cb1da-bd8b-44ca-86de-823e439d3824

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ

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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution (f : Fin M → α → ℂ) (s : ℕ) (x : α) :
    conj (bigU f s x)
      = ∑ a : Fin M, ∑ b : Fin M,
          (psi (((2:ℝ)⁻¹) ^ s * ((b : ℤ) - (a : ℤ))) : ℂ) * (conj (f a x) * f b x) := by
  rw [bigU, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
end Auto
