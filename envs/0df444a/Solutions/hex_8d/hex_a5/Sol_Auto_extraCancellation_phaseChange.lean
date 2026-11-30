-- Prove2me | solution 1 for Auto.extraCancellation_phaseChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:07:50.57688+00:00
-- url     : https://prove2.me/submissions/308a2ddd-943e-4776-beec-78edc240bf11

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_aa.hex_be.Thm_Auto_conj_mul_self_of_norm_one
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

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
    (h29 : ExtraCancellation μ f) (c : Fin N → ℂ) (hc : ∀ n, ‖c n‖ = 1) :
    ExtraCancellation μ (phaseChange f c) where
  vanish i j k hjk := by
    have hx : ∀ x : α,
        (phaseChange f c i x * conj (phaseChange f c i x)) *
          (phaseChange f c j x * conj (phaseChange f c k x))
        = (c j * conj (c k)) *
            ((f i x * conj (f i x)) * (f j x * conj (f k x))) := by
      intro x
      unfold phaseChange
      simp only [map_mul]
      have hci : c i * conj (c i) = 1 := by
        rw [mul_comm]
        exact conj_mul_self_of_norm_one (hc i)
      calc c i * f i x * (conj (c i) * conj (f i x)) *
            (c j * f j x * (conj (c k) * conj (f k x)))
          = (c i * conj (c i)) * ((c j * conj (c k)) *
              ((f i x * conj (f i x)) * (f j x * conj (f k x)))) := by ring
        _ = (c j * conj (c k)) *
              ((f i x * conj (f i x)) * (f j x * conj (f k x))) := by
            rw [hci, one_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall hx),
      MeasureTheory.integral_const_mul, h29.vanish i j k hjk, mul_zero]
end Auto
