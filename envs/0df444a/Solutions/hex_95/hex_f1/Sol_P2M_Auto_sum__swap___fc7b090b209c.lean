-- Prove2me | solution 1 for P2M_Auto_sum__swap___fc7b090b209c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:14:30.701723+00:00
-- url     : https://prove2.me/submissions/b1f99bc6-8536-44bb-b547-2d4c87de52f5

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
namespace Auto
theorem _root_.solution {N : ℕ} (W : Fin N → Fin N → Fin N → ℝ) :
    (∑ j, ∑ k, ∑ l, W j k l) = ∑ j, ∑ k, ∑ l, W k j l := Finset.sum_comm
end Auto
