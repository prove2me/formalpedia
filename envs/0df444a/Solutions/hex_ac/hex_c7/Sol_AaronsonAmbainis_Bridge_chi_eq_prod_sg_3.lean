-- Prove2me | solution 3 for AaronsonAmbainis.Bridge.chi_eq_prod_sg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:34:04.281577+00:00
-- url     : https://prove2.me/submissions/f13d79ae-4e40-40e6-af36-e3aeaf1aaf46

import Definitions.hex_45.hex_d7.Def_AaronsonAmbainis_Bridge_Basic
import Definitions.hex_eb.hex_07.Def_AaronsonAmbainis_Bridge_Fourier
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
theorem solution {ι : Type*} (S : Finset ι) (x : Cube ι) : chi S x = ∏ i ∈ S, sg (x i) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold chi; first | rfl | ring | abel | norm_num | simp_all | grind)
