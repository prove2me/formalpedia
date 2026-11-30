-- Prove2me | solution 1 for P2M_Auto_sum__swap___31e4eecd68f3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:15:41.318118+00:00
-- url     : https://prove2.me/submissions/ab98fd57-57b2-4809-b177-71361a61e5e0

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
    (∑ j, ∑ k, ∑ l, W j k l) = ∑ j, ∑ k, ∑ l, W l k j :=
  calc (∑ j, ∑ k, ∑ l, W j k l)
      = ∑ j, ∑ l, ∑ k, W j k l := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ k, W j k l := Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ j, W j k l := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
end Auto
