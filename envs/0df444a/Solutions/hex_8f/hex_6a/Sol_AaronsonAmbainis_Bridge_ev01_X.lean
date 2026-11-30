-- Prove2me | solution 1 for AaronsonAmbainis.Bridge.ev01_X
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:18:38.747329+00:00
-- url     : https://prove2.me/submissions/c4a08e35-c1bb-48a9-84eb-60d6ab4c5950

import Definitions.hex_a5.hex_8b.Def_AaronsonAmbainis_Bridge_Capstone
import Definitions.hex_26.hex_88.Def_AaronsonAmbainis_Bridge_Instance
import Theorems.hex_a1.hex_32.Thm_AaronsonAmbainis_DetLow_flipSet_flipSet_singleton
import Theorems.hex_69.hex_1f.Thm_AaronsonAmbainis_DetLow_flipSet_singleton_self
import Theorems.hex_a4.hex_0b.Thm_AaronsonAmbainis_Row_sgn_false
import Theorems.hex_ba.hex_8d.Thm_AaronsonAmbainis_Row_sgn_true
attribute [local simp] AaronsonAmbainis.DetLow.flipSet_flipSet_singleton
attribute [local simp] AaronsonAmbainis.DetLow.flipSet_singleton_self
attribute [local simp] AaronsonAmbainis.Row.sgn_false
attribute [local simp] AaronsonAmbainis.Row.sgn_true



set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset MvPolynomial
namespace AaronsonAmbainis.Bridge
theorem _root_.solution {N : ℕ} (i : Fin N) (Y : Fin N → Bool) :
    ev01 (MvPolynomial.X i : MvPolynomial (Fin N) ℝ) Y = if Y i then 1 else 0 := by
  simp [ev01]
end AaronsonAmbainis.Bridge
