-- Prove2me | solution 1 for P2M_Auto_pairingSum_swap___e299df9c24a5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:07:10.563813+00:00
-- url     : https://prove2.me/submissions/a78e65f0-392c-444b-a65c-88cb0c113229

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
    pairingSum f i j k l x = pairingSum f j i k l x := by
  unfold pairingSum
  rw [symForm_comm f j i]
  ring
end Auto
