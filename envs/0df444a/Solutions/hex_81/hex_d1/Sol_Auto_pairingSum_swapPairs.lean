-- Prove2me | solution 1 for Auto.pairingSum_swapPairs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:08:07.483483+00:00
-- url     : https://prove2.me/submissions/ac14ba03-8458-446b-97fe-0f8cd037a44f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_66.hex_3f.Thm_Auto_symForm_comm

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (i j k l : Fin N) (x : α) :
    pairingSum f i j k l x = pairingSum f k l i j x := by
  unfold pairingSum
  rw [symForm_comm f k i, symForm_comm f l j, symForm_comm f k j, symForm_comm f l i]
  ring
end Auto
