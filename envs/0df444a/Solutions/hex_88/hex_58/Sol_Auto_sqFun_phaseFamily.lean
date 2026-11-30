-- Prove2me | solution 1 for Auto.sqFun_phaseFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:50:20.284864+00:00
-- url     : https://prove2.me/submissions/27ec15d7-bbf0-4aaf-ad07-ec7d708bc037

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_3a.hex_0e.Thm_Auto_norm_eZ
public import Theorems.hex_26.hex_9a.Thm_Auto_sqFun_phase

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) :
    sqFun (phaseFamily f θ) x = sqFun f x :=
  sqFun_phase f (fun n ↦ eZ (n : ℤ) θ) (fun _ ↦ norm_eZ _ _) x
end Auto
