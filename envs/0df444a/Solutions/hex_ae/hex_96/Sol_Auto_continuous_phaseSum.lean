-- Prove2me | solution 1 for Auto.continuous_phaseSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:34:32.264258+00:00
-- url     : https://prove2.me/submissions/24f10e72-0469-42c9-ae1c-af80bbd6c58a

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    Continuous fun θ : ℝ ↦ phaseSum f θ x :=
  continuous_finsetSum _ fun _ _ ↦ (continuous_eZ _).mul continuous_const
end Auto
