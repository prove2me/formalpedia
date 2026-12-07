-- Prove2me | solution 2 for AaronsonAmbainis.Bridge.chi_eq_prod_sg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:09.864501+00:00
-- url     : https://prove2.me/submissions/97333d40-f264-4250-913a-d31b1050f8aa

import Definitions.hex_45.hex_d7.Def_AaronsonAmbainis_Bridge_Basic
import Definitions.hex_eb.hex_07.Def_AaronsonAmbainis_Bridge_Fourier
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
theorem solution {ι : Type*} (S : Finset ι) (x : Cube ι) : chi S x = ∏ i ∈ S, sg (x i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
