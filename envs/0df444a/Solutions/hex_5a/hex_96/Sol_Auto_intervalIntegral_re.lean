-- Prove2me | solution 1 for Auto.intervalIntegral_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:33:10.355371+00:00
-- url     : https://prove2.me/submissions/1c0263a9-1f20-425d-8823-c255204043e6

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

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
theorem _root_.solution {G : ℝ → ℂ} (h : IntervalIntegrable G volume 0 1) :
    (∫ θ in (0:ℝ)..1, (G θ).re) = (∫ θ in (0:ℝ)..1, G θ).re := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact _root_.integral_re h.1
end Auto
