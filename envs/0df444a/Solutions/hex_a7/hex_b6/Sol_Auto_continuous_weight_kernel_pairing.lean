-- Prove2me | solution 1 for Auto.continuous_weight_kernel_pairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:33:33.321313+00:00
-- url     : https://prove2.me/submissions/054f612f-79e0-4571-baf9-5b744e814c19

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_0b.hex_8b.Thm_Auto_integral_weight_bigVphase_eq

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
    (W : α → ℂ) (Kf : ℝ → ℂ) (hKf : Continuous Kf)
    (hint : ∀ i j : Fin N, Integrable (fun x ↦ W x * (f i x * conj (f j x))) μ) :
    Continuous fun θ : ℝ ↦
      Kf θ * ∫ x, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ := by
  have h : (fun θ : ℝ ↦ Kf θ * ∫ x, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ)
      = fun θ : ℝ ↦ Kf θ * ∑ i : Fin N, ∑ j : Fin N,
          (-((((i : ℤ) - (j : ℤ)).sign : ℝ) : ℂ) * eZ ((i : ℤ) - (j : ℤ)) θ) *
            ∫ x, W x * (f i x * conj (f j x)) ∂μ :=
    funext fun θ ↦ by rw [integral_weight_bigVphase_eq W hint θ]
  rw [h]
  exact hKf.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const.mul (continuous_eZ _)).mul continuous_const)
end Auto
