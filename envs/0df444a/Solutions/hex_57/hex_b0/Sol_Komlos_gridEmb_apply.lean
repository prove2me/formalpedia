-- Prove2me | solution 1 for Komlos.gridEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:32:33.836379+00:00
-- url     : https://prove2.me/submissions/c9730e60-e2e4-467c-ae08-dd95ebdd7e16

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
namespace Komlos
theorem _root_.solution (d N : ℕ) (g : Fin d → ℤ) (k : Fin d) :
    gridEmb d N g k = (g k : ℝ) / N := rfl
end Komlos
