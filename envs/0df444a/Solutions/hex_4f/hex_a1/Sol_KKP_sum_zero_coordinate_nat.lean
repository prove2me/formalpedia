-- Prove2me | solution 1 for KKP.sum_zero_coordinate_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:23.5068+00:00
-- url     : https://prove2.me/submissions/e4b34d06-9843-4f7b-b9c5-3dac0f347835

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) (t : ℕ) :
    (∑ a : Fin s, if a.val = 0 then t else 0) = t := by
  let a₀ : Fin s := ⟨0, hs⟩
  have heq (a : Fin s) : (a.val = 0) ↔ a = a₀ := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; subst a; rfl
  simp only [heq]
  simp
end KKP
