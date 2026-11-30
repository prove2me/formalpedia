-- Prove2me | solution 1 for Auto.aestronglyMeasurable_symForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:21:21.923157+00:00
-- url     : https://prove2.me/submissions/889bd0aa-9680-40cd-a6a8-700ecb8a14d5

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
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j : Fin N) :
    AEStronglyMeasurable (fun x ↦ symForm f i j x) μ := by
  unfold symForm imForm
  split_ifs
  · exact (((hf i).aestronglyMeasurable).mul ((hf j).aestronglyMeasurable).star).im
  · exact (((hf j).aestronglyMeasurable).mul ((hf i).aestronglyMeasurable).star).im
  · exact aestronglyMeasurable_const
end Auto
