-- Prove2me | solution 1 for HsVirial.signedList_eq_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:06.410158+00:00
-- url     : https://prove2.me/submissions/ab35332e-f201-4ae8-88c7-5166d1d8c024

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume

set_option autoImplicit true
open HsVirial
namespace HsVirial
theorem _root_.solution {A : Type} (xs : List A)
    (size : A -> Nat) (rank : Nat)
    (same_sign : forall a, a ∈ xs ->
      paritySign (size a) = paritySign rank) :
    signedList xs size =
      sumInt (xs.map (fun _ => paritySign rank)) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      have ha : paritySign (size a) = paritySign rank :=
        same_sign a (List.mem_cons_self)
      have htail : forall b, b ∈ as ->
          paritySign (size b) = paritySign rank := by
        intro b hb
        exact same_sign b (List.mem_cons_of_mem a hb)
      unfold signedList
      change paritySign (size a) +
          sumInt (as.map (fun b => paritySign (size b))) =
        paritySign rank + sumInt (as.map (fun _ => paritySign rank))
      rw [ha]
      exact congrArg (fun z => paritySign rank + z) (ih htail)
end HsVirial
