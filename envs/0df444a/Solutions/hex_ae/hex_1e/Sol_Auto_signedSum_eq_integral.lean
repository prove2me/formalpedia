-- Prove2me | solution 1 for Auto.signedSum_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:04.448994+00:00
-- url     : https://prove2.me/submissions/91ec8f72-5353-4e5d-b974-7f08f9829289

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_0f.hex_87.Thm_Auto_eZ_add
public import Theorems.hex_58.hex_96.Thm_Auto_integral_hilbertKernel_mul_eZ
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_dc.hex_4d.Thm_Auto_signedSum_eq_sum_sign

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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) :
    signedSum f m x
      = -I * ∫ θ in (0:ℝ)..1, (hilbertKernel N θ : ℂ) * eZ (-(m : ℤ)) θ * phaseSum f θ x := by
  have hcont : ∀ k : ℤ, IntervalIntegrable
      (fun θ : ℝ ↦ (hilbertKernel N θ : ℂ) * eZ k θ) volume 0 1 := by
    intro k
    exact ((Complex.continuous_ofReal.comp (continuous_hilbertKernel N)).mul
      (continuous_eZ k)).intervalIntegrable _ _
  have hexp : ∀ θ : ℝ, (hilbertKernel N θ : ℂ) * eZ (-(m : ℤ)) θ * phaseSum f θ x
      = ∑ n : Fin N, ((hilbertKernel N θ : ℂ) * eZ ((n : ℤ) - (m : ℤ)) θ) * f n x := by
    intro θ
    rw [phaseSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show ((n : ℤ) - (m : ℤ)) = (-(m : ℤ)) + (n : ℤ) by ring, eZ_add]
    ring
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hexp θ),
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
      (f := fun (n : Fin N) (θ : ℝ) ↦
        ((hilbertKernel N θ : ℂ) * eZ ((n : ℤ) - (m : ℤ)) θ) * f n x)
      (fun n _ ↦ (hcont _).mul_const _)]
  have hterm : ∀ n : Fin N,
      (∫ θ in (0:ℝ)..1, ((hilbertKernel N θ : ℂ) * eZ ((n : ℤ) - (m : ℤ)) θ) * f n x)
        = (-I * ((((n : ℤ) - (m : ℤ)).sign : ℤ) : ℂ)) * f n x := by
    intro n
    rw [intervalIntegral.integral_mul_const, integral_hilbertKernel_mul_eZ N _ ?_]
    have h1 : (n : ℕ) < N := n.isLt
    have h2 : (m : ℕ) < N := m.isLt
    omega
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.mul_sum, signedSum_eq_sum_sign,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← mul_assoc, show (-I : ℂ) * (-I * ((((n : ℤ) - (m : ℤ)).sign : ℤ) : ℂ))
    = (I * I) * ((((n : ℤ) - (m : ℤ)).sign : ℤ) : ℂ) by ring, Complex.I_mul_I]
  ring
end Auto
