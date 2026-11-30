-- Prove2me | solution 1 for AaronsonAmbainis.Row.chi_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:05:53.489742+00:00
-- url     : https://prove2.me/submissions/c582d035-857d-4f00-9b2b-deac8cbc779a

import Definitions.hex_9c.hex_a5.Def_AaronsonAmbainis_RowDefs
import Definitions.hex_32.hex_66.Def_AaronsonAmbainis_Row_Chi
import Theorems.hex_ba.hex_8d.Thm_AaronsonAmbainis_Row_sgn_true
import Theorems.hex_a4.hex_0b.Thm_AaronsonAmbainis_Row_sgn_false
attribute [local simp] AaronsonAmbainis.Row.sgn_true
attribute [local simp] AaronsonAmbainis.Row.sgn_false

set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Row
open Finset
variable {ι : Type*}
namespace AaronsonAmbainis.Row
theorem _root_.solution (U : Finset ι) : chi U (zero ι) = 1 := by
  simp [chi, zero]
end AaronsonAmbainis.Row
