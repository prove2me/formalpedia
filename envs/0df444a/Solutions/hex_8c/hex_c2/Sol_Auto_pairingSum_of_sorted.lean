-- Prove2me | solution 1 for Auto.pairingSum_of_sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:08:45.848204+00:00
-- url     : https://prove2.me/submissions/63525195-1b22-4a5a-858d-f84d4af7cab8

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_43.hex_df.Thm_Auto_imForm_quartic
public import Theorems.hex_ba.hex_6c.Thm_Auto_symForm_of_lt

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) {i j k l : Fin N}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (x : α) :
    pairingSum f i j k l x
      = (f i x * f l x * conj (f j x * f k x)
          - f i x * f j x * conj (f k x * f l x)).re := by
  rw [pairingSum, symForm_of_lt f hij, symForm_of_lt f hkl, symForm_of_lt f (hij.trans hjk),
    symForm_of_lt f (hjk.trans hkl), symForm_of_lt f (hij.trans (hjk.trans hkl)),
    symForm_of_lt f hjk]
  exact imForm_quartic f i j k l x
end Auto
