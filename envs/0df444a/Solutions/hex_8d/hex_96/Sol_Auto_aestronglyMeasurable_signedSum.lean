-- Prove2me | solution 1 for Auto.aestronglyMeasurable_signedSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:37:42.719015+00:00
-- url     : https://prove2.me/submissions/3a051229-97b9-4a4b-8ed9-43a3899f4df1

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_65.hex_54.Thm_Auto_aestronglyMeasurable_finsetSum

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
    (hf : ∀ n, MemLp (f n) 4 μ) (m : Fin N) :
    AEStronglyMeasurable (fun x ↦ signedSum f m x) μ := by
  unfold signedSum
  exact (aestronglyMeasurable_finsetSum _ fun n _ ↦ (hf n).aestronglyMeasurable).sub
    (aestronglyMeasurable_finsetSum _ fun n _ ↦ (hf n).aestronglyMeasurable)
end Auto
