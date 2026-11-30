-- Prove2me | solution 1 for Komlos.cubeP_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:11:05.273083+00:00
-- url     : https://prove2.me/submissions/c8f0c62f-5b39-4d84-aa7d-d8997ec02821

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
namespace Komlos
theorem _root_.solution (d N : ℕ) (g : Fin d → ℤ) : cubeP d N g = cubeF d N g ^ 2 :=
  Finsupp.onFinset_apply
end Komlos
