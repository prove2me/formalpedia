-- Prove2me | solution 1 for SquareMaximality.rectangle_sdiff_card_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:39.62235+00:00
-- url     : https://prove2.me/submissions/57681d04-cbd1-42fb-a827-54e9cf27f274

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
attribute [local simp] SquareMaximality.rectangle_card

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hS : S ⊆ rectangle a b r s) :
    (rectangle a b r s \ S).card = r * s - S.card := by
  rw [Finset.card_sdiff_of_subset hS, rectangle_card]
end SquareMaximality
