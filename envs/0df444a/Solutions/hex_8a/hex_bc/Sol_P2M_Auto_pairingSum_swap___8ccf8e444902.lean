-- Prove2me | solution 1 for P2M_Auto_pairingSum_swap___8ccf8e444902
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:05:34.336897+00:00
-- url     : https://prove2.me/submissions/3c748361-a708-489e-8dac-cffb62fe502c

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
    pairingSum f i j k l x = pairingSum f i j l k x := by
  unfold pairingSum
  rw [symForm_comm f l k]
  ring
end Auto
