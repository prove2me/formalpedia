-- Prove2me | solution 1 for AaronsonAmbainis.Bridge.rowBound_of_printed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:53:55.201537+00:00
-- url     : https://prove2.me/submissions/0282a9c5-b588-46a3-bdcd-c1bdf41ddde1

import Definitions.hex_5b.hex_93.Def_AaronsonAmbainis_Bridge_Poly
import Definitions.hex_0b.hex_d3.Def_AaronsonAmbainis_Bridge_Transport
import Definitions.hex_00.hex_ba.Def_AaronsonAmbainis_Bridge_ZeroOne
import Definitions.hex_00.hex_cb.Def_AaronsonAmbainis_Bridge_PrintedRow
import Theorems.hex_39.hex_98.Thm_AaronsonAmbainis_Bridge_rowBoundFin_of_restricted
import Theorems.hex_68.hex_16.Thm_AaronsonAmbainis_Bridge_hasDegreeLE_iff_poly_zo
import Theorems.hex_9d.hex_48.Thm_AaronsonAmbainis_Bridge_rowBound_of_fin


set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset MvPolynomial
namespace AaronsonAmbainis.Bridge
theorem _root_.solution (h : FbsDegPrinted) : RowBound :=
  rowBound_of_fin (rowBoundFin_of_restricted
    (fun n d hn hd f hf hdeg => h n d hn hd f hf (hasDegreeLE_iff_poly_zo.mp hdeg)))
end AaronsonAmbainis.Bridge
