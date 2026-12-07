-- Prove2me | solution 2 for Komlos.cubeP_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:25.068318+00:00
-- url     : https://prove2.me/submissions/d9c2716f-8bde-4d10-a3f8-bd1b94fac849

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
theorem solution (d N : ℕ) (g : Fin d → ℤ) : cubeP d N g = cubeF d N g ^ 2 := by 
  rfl
