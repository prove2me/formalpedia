-- Prove2me | solution 1 for Auto.integral_pairingSum_of_sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:32:06.882692+00:00
-- url     : https://prove2.me/submissions/16b7558e-8fd5-46b9-9876-65735c22c034

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_8c.hex_c2.Thm_Auto_pairingSum_of_sorted
public import Theorems.hex_de.hex_51.Thm_Auto_integrable_quadruple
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
    (hf : OrderedSuperorthogonal μ f) {i j k l : Fin N}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ∫ x, pairingSum f i j k l x ∂μ = 0 := by
  have hB : Integrable (fun x ↦ f i x * f l x * conj (f j x * f k x)) μ :=
    integrable_quadruple hf.memLp i l j k
  have hA : Integrable (fun x ↦ f i x * f j x * conj (f k x * f l x)) μ :=
    integrable_quadruple hf.memLp i j k l
  have h1 : (∫ x, f i x * f l x * conj (f j x * f k x) ∂μ) = 0 := by
    have h := hf.vanishB i j k l hij hjk hkl
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [map_mul]; ring)
  have h2 : (∫ x, f i x * f j x * conj (f k x * f l x) ∂μ) = 0 := by
    have h := hf.vanishA i j k l hij hjk hkl
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [map_mul]; ring)
  calc ∫ x, pairingSum f i j k l x ∂μ
      = ∫ x, (f i x * f l x * conj (f j x * f k x)
          - f i x * f j x * conj (f k x * f l x)).re ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦
          pairingSum_of_sorted f hij hjk hkl x)
    _ = (∫ x, (f i x * f l x * conj (f j x * f k x)
          - f i x * f j x * conj (f k x * f l x)) ∂μ).re :=
        _root_.integral_re (hB.sub hA)
    _ = 0 := by rw [integral_sub hB hA, h1, h2, sub_zero, Complex.zero_re]
end Auto
