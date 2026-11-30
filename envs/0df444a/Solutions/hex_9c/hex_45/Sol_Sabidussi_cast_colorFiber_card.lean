-- Prove2me | solution 1 for Sabidussi.cast_colorFiber_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:11:29.979452+00:00
-- url     : https://prove2.me/submissions/579773fe-c445-4e43-a464-7fbfd8773bd5

import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
import Definitions.hex_dc.hex_25.Def_Sabidussi_Parity
import Theorems.hex_d1.hex_62.Thm_Sabidussi_bracketRightHom_apply
import Theorems.hex_2b.hex_6d.Thm_Sabidussi_bracket_self
import Theorems.hex_da.hex_ee.Thm_Sabidussi_tripleDifference_one
import Theorems.hex_dc.hex_f5.Thm_Sabidussi_tripleDifference_two
import Theorems.hex_9b.hex_dd.Thm_Sabidussi_tripleDifference_zero
attribute [local simp] Sabidussi.bracketRightHom_apply
attribute [local simp] Sabidussi.bracket_self
attribute [local simp] Sabidussi.tripleDifference_one
attribute [local simp] Sabidussi.tripleDifference_two
attribute [local simp] Sabidussi.tripleDifference_zero



set_option autoImplicit true
open Sabidussi
open scoped BigOperators
namespace Sabidussi
theorem _root_.solution {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → Color) (c : Color) :
    ((colorFiber f c).card : F₂) = ∑ i, if f i = c then 1 else 0 := by
  symm
  simpa [colorFiber] using
    (Finset.sum_boole (R := F₂) (fun i ↦ f i = c) Finset.univ)
end Sabidussi
