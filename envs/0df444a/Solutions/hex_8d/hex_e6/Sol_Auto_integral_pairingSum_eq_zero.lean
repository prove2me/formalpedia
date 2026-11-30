-- Prove2me | solution 1 for Auto.integral_pairingSum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:37:56.11473+00:00
-- url     : https://prove2.me/submissions/3868d644-fc88-4dd6-b65a-c5a3333db254

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_dc.hex_4b.Thm_Auto_pairingSum_eq_sorted
public import Theorems.hex_8e.hex_08.Thm_Auto_integral_pairingSum_of_sorted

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
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∫ x, pairingSum f i j k l x ∂μ = 0 := by
  obtain ⟨a, b, c, d, h1, h2, h3, he⟩ := pairingSum_eq_sorted f hij hik hil hjk hjl hkl
  rw [integral_congr_ae (Filter.Eventually.of_forall he)]
  exact integral_pairingSum_of_sorted hf h1 h2 h3
end Auto
